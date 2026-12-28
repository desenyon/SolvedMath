module
public import J.Cell

@[expose] public section
noncomputable section
namespace Web
open Real Finset

variable {p b : ℝ} {n : ℕ}

def grid (p b : ℝ) (i : ℕ) := (i:ℝ)/p - b
def samples (p b : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f (grid p b i)
def strip (p b : ℝ) (i : ℕ) := (f (grid p b i) + f (grid p b (i+1))) / 2

theorem g0 : grid p b 0 = -b := by simp [grid]
theorem gend (hp : 0 < p) (he : 2*p*b = n) : grid p b n = b := by
  unfold grid
  field_simp
  linarith

theorem gap (p b : ℝ) (i : ℕ) : grid p b (i+1) - grid p b i = 1/p := by
  simp [grid,add_div]

theorem span_grid (hp : 0 < p) (he : 2*p*b = n) {i : ℕ} (hi : i ≤ n) :
    -b ≤ grid p b i ∧ grid p b i ≤ b := by
  have hm : Monotone (grid p b) := monotone_nat_of_le_succ fun j =>
    sub_nonneg.mp (by rw [gap]; positivity)
  exact ⟨g0 ▸ hm (Nat.zero_le i),(hm hi).trans_eq (gend hp he)⟩

theorem sums (hp : 0 < p) (he : 2*p*b = n) :
    (∑ i ∈ range n, strip p b i) = samples p b n - f b ∧
    (∑ i ∈ range n, (H (grid p b (i+1))-H (grid p b i))) = 2*H b := by
  have h1 : samples p b n = (∑ i ∈ range n, f (grid p b i)) + f b := by
    rw [samples,sum_range_succ,gend hp he]
  have h2 : samples p b n = (∑ i ∈ range n, f (grid p b (i+1))) + f b := by
    rw [samples,sum_range_succ',g0,f_neg]
  constructor
  · unfold strip
    rw [← sum_div,sum_add_distrib]
    linarith
  · rw [sum_range_sub (fun i => H (grid p b i)),gend hp he,g0,H_neg]
    ring

theorem grid_upper (hp : 0 < p) (hn : 0 < n) (hb : 0 < b) (hm : b < 1/2)
    (he : 2*p*b = n) : samples p b n < (n+1:ℝ)*c*(1-2*b) := by
  have h1 : ∑ i ∈ range n, strip p b i <
      ∑ i ∈ range n, p*(H (grid p b (i+1))-H (grid p b i)) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    intro i hi
    have h := mem_range.mp hi
    have hz (k : ℕ) (hk : k ≤ n) : grid p b k ∈ zone := by
      obtain ⟨a,d⟩ := span_grid hp he hk
      exact ⟨by linarith,by linarith⟩
    have hu := trap (hz _ h.le) (hz _ h) (sub_pos.mp (by rw [gap]; positivity))
    rw [gap, mul_div_assoc,one_div,← div_eq_inv_mul,div_lt_iff₀ hp] at hu
    rwa [mul_comm p]
  obtain ⟨hs,ht⟩ := sums hp he
  rw [hs,←mul_sum,ht] at h1
  have h2 : (n+1:ℝ)*f b ≤ samples p b n := by
    have h : ∑ _ ∈ range (n+1), f b ≤ samples p b n := by
      apply sum_le_sum
      intro i hi
      obtain ⟨a,d⟩ := span_grid hp he (Nat.le_of_lt_succ (mem_range.mp hi))
      exact min_end hm a d
    simpa using h
  have h3 : samples p b n - f b < (n:ℝ)*c*(1-2*b) := by
    refine h1.trans_le ?_
    rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_left (envelope hb hm) hp.le]
  have hp' : (0:ℝ) < n := by exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ hp'.le
  linarith only [h2,mul_lt_mul_of_pos_left h3 (show 0 < (n+1:ℝ) by positivity)]

theorem grid_lower (hp : 0 < p) (he : 2*p*edge = n) :
    p*(c/8-3.15/10^8)*2 - 12 ≤ samples p edge n := by
  have h1 : ∑ i ∈ range n, p*(H (grid p edge (i+1))-H (grid p edge i)) ≤
      ∑ i ∈ range n, (strip p edge i + 7*(1/p)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have hu := trap_lower (span_grid hp he h.le).1 (span_grid hp he h).2
      (sub_pos.mp (by rw [gap]; positivity))
    rw [gap,one_div,← div_eq_inv_mul,le_div_iff₀ hp] at hu
    unfold strip
    rw [mul_comm p,one_div]
    exact hu
  obtain ⟨hs,ht⟩ := sums hp he
  rw [← mul_sum,ht,sum_add_distrib,hs,sum_const,card_range,nsmul_eq_mul] at h1
  have hh : (n:ℝ)*(7*(1/p)) = 14*edge := by rw [←he]; field_simp; ring
  have hf : -1 ≤ f edge := by
    obtain ⟨t,ht,h⟩ := secant quarter_mem edge_mem (by norm_num [edge])
    have hq := (slope_band (by unfold edge; linarith [ht.1]) ht.2.le).1
    rw [f_quarter] at h
    unfold edge at *
    linarith
  have hq : c/8 - 3.15/10^8 ≤ H edge := by unfold c; linarith [floor_edge]
  rw [hh] at h1
  have hm := mul_le_mul_of_nonneg_left hq hp.le
  unfold edge at *
  linarith only [hm,h1,hf]
