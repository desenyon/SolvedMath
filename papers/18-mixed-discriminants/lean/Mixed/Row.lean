module
public import Mixed.Moments

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset Polynomial

variable {I : Type*} [DecidableEq I] {a : I → ℝ} {s : Finset I}
def value (a : I → ℝ) (s : Finset I) := avg (law a s) g
def drop (a : I → ℝ) (s : Finset I) (i : I) := value a s - value a (s.erase i)

theorem drop_formula (a : I → ℝ) {i : I} (hi : i ∈ s) :
    drop a s i = a i * avg (law a (s.erase i)) (fun k => delta (k+1)) := by
  rw [drop,value,value,remove a hi]
  simp only [delta,Nat.add_sub_cancel,avg_sub]
  ring

theorem drop_sum (a : I → ℝ) (s : Finset I) :
    ∑ i ∈ s, drop a s i = avg (law a s) (fun k => k * delta k) := by
  rw [size_bias]
  exact Finset.sum_congr rfl fun _ hi => drop_formula a hi

theorem drop_cap (ha : UnitRow a) (s : Finset I) :
    ∑ i ∈ s, drop a s i ≤ 1 := by
  rw [drop_sum,← avg_const a s 1]
  exact avg_le ha _ delta_cap

theorem drop_balance (ha : UnitRow a) (hc : Certain a s) :
    value a s + ∑ i ∈ s, drop a s i =
      avg (law a s) (fun k => log k) + avg (law a s) delta := by
  rw [drop_sum,value,← avg_add,← avg_add]
  exact le_antisymm (avg_pos_le ha hc (fun k hk => (g_delta k hk).le))
    (avg_pos_le ha hc (fun k hk => (g_delta k hk).ge))

def fee (k : ℕ) := 1 - exp (-delta k)

theorem exp_tangent (u v : ℝ) : exp u * (1 + (v-u)) ≤ exp v := by
  rw [← show exp u * exp (v-u) = exp v by rw [← exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_one_le_exp (v-u)) (exp_pos _).le

theorem discount (ha : UnitRow a) {i : I} (hi : i ∈ s) :
    exp (drop a s i - avg (law a s) delta) ≤
      1 - (1-a i)*avg (law a (s.erase i)) fee := by
  rw [drop_formula a hi,remove a hi delta]
  let p := law a (s.erase i)
  let u := -(1-a i)*avg p delta
  have he : a i * avg p (fun k => delta (k+1)) -
      ((1-a i) * avg p delta + a i * avg p (fun k => delta (k+1))) = u := by
    unfold u; ring
  rw [he]
  have h : avg p (fun k => exp u * ((1-u) - delta k)) ≤ avg p (fun k => 1 - fee k) := by
    apply avg_le ha
    intro k
    simpa only [fee,sub_sub_cancel,show 1-u-delta k = 1 + (-delta k-u) by ring] using
      exp_tangent u (-delta k)
  rw [avg_mul,avg_sub,avg_sub p (fun _ => 1) fee,avg_const,avg_const] at h
  have h0 := exp_tangent u 0
  rw [exp_zero] at h0
  have hb := add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (ha i).2))
    (mul_le_mul_of_nonneg_left h0 (ha i).1)
  change exp u ≤ 1 - (1-a i)*avg p fee
  convert hb using 1
  · unfold u; ring
  · ring

theorem total_fee (ha : UnitRow a) (hc : Certain a s) :
    mean a s * (log (mean a s) - avg (law a s) (fun k => log k)) ≤
      ∑ i ∈ s, a i * (1-a i) * avg (law a (s.erase i)) fee := by
  have hh : avg (law a s) (fun k => k * log k) -
      mean a s * avg (law a s) (fun k => log k) ≤
      (∑ i ∈ s, a i*(1-a i)*avg (law a (s.erase i)) fee) +
      ∑ i ∈ s, a i*(1-a i)*avg (law a (s.erase i)) (fun k => 1/(2*((k:ℝ)+2))) := by
    rw [cov a s (fun k => log k),← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_add,← avg_add]
    by_cases hy : a i = 1
    · simp [hy]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2))
    obtain ⟨j,hj,he⟩ := hc
    apply avg_pos_le ha ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,he⟩
    intro k hk
    push_cast
    unfold fee
    linarith [delta_error k hk]
  linarith [log_cost ha hc]

theorem row (ha : UnitRow a) (hc : Certain a s) :
    ∑ i ∈ s, a i * exp (drop a s i - value a s - ∑ j ∈ s, drop a s j) ≤ 1 := by
  let L := avg (law a s) (fun k => log k)
  have hm := certain_mean ha hc
  have h : (∑ i ∈ s, a i * exp (drop a s i - avg (law a s) delta)) ≤ exp L := by
    have hs : (∑ i ∈ s, a i * exp (drop a s i - avg (law a s) delta)) ≤
        mean a s - ∑ i ∈ s, a i * (1-a i) * avg (law a (s.erase i)) fee := by
      rw [mean,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i hi
      linarith [mul_le_mul_of_nonneg_left (discount ha hi) (ha i).1]
    have he := exp_tangent (log (mean a s)) L
    rw [exp_log (by linarith)] at he
    unfold L at *
    linarith [total_fee ha hc]
  apply le_of_mul_le_mul_right _ (exp_pos L)
  rw [Finset.sum_mul,one_mul]
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← exp_add]
  congr 2
  unfold L
  linarith [drop_balance ha hc]

end Mixed
