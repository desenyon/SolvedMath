module
public import Mixed.Law
public import Mixed.Entropy

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset Polynomial

variable {I : Type*} [DecidableEq I] {a : I → ℝ} {s : Finset I}
def Certain (a : I → ℝ) (s : Finset I) : Prop := ∃ i ∈ s, a i = 1

theorem avg_pos_le (ha : UnitRow a) (hc : Certain a s) {f h : ℕ → ℝ}
    (hle : ∀ n, 1 ≤ n → f n ≤ h n) : avg (law a s) f ≤ avg (law a s) h := by
  obtain ⟨i,hi,he⟩ := hc
  rw [remove a hi f,remove a hi h,he]
  simp only [sub_self,zero_mul,zero_add,one_mul]
  exact avg_le ha _ (fun n => hle (n+1) (by omega))

theorem certain_mean (ha : UnitRow a) (hc : Certain a s) : 1 ≤ mean a s := by
  rw [← avg_size,← avg_const a s 1]
  exact avg_pos_le ha hc fun k hk => by exact_mod_cast hk

theorem harmonic (ha : UnitRow a) (s : Finset I) :
    avg (law a s) (fun k => 1 / (2*((k:ℝ)+2))) ≤ 1 / (2*(mean a s+1)) := by
  have hm : 0 ≤ mean a s := Finset.sum_nonneg fun i _ => (ha i).1
  let f (k : ℕ) := 1 / (2*((k:ℝ)+2))
  let h (k : ℕ) := 1 / (2*((k:ℝ)+1))
  have hh : ∀ k, h (k+1) = f k := by intro k; unfold h f; push_cast; ring_nf
  have hp : mean a s * avg (law a s) f ≤ avg (law a s) (fun k => k * h k) := by
    rw [size_bias,mean,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (ha i).1
    simp_rw [hh]
    rw [remove a hi f]
    have hn : avg (law a (s.erase i)) (fun k => f (k+1)) ≤ avg (law a (s.erase i)) f := by
      apply avg_le ha
      intro k
      unfold f
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    linarith [mul_le_mul_of_nonneg_left hn (ha i).1]
  have hq : avg (law a s) (fun k => k * h k) + avg (law a s) f ≤ 1/2 := by
    rw [← avg_add,← avg_const a s (1/2)]
    apply avg_le ha
    intro k
    unfold f h
    field_simp
    linarith
  rw [le_div_iff₀' (by positivity)]
  change 2 * (mean a s + 1) * avg (law a s) f ≤ 1
  linarith

theorem central (a : I → ℝ) (s : Finset I) (f : ℕ → ℝ) :
    avg (law a s) (fun k => ((k:ℝ) - mean a s) * f k) =
    ∑ i ∈ s, a i * (1-a i) * avg (law a (s.erase i)) (fun k => f (k+1) - f k) := by
  simp only [sub_mul,avg_sub,avg_mul,cov]

theorem second (a : I → ℝ) (s : Finset I) :
    avg (law a s) (fun k => ((k:ℝ) - mean a s)^2) = variance a s := by
  simp only [sq]
  rw [central,variance]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun k : ℕ => ((k+1:ℕ):ℝ) - mean a s - ((k:ℝ) - mean a s)) =
      (fun _ => (1:ℝ)) := by funext k; push_cast; ring
  rw [he,avg_const,mul_one]

theorem third (a : I → ℝ) (s : Finset I) :
    avg (law a s) (fun k => ((k:ℝ) - mean a s)^3) =
    ∑ i ∈ s, a i * (1-a i) * (1-2*a i) := by
  simp_rw [show ∀ x : ℝ, x^3 = x*x^2 by intro; ring]
  rw [central]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun k : ℕ => (((k+1:ℕ):ℝ) - mean a s)^2 - ((k:ℝ) - mean a s)^2) =
      (fun k : ℕ => 2*(k:ℝ) + (1-2*mean a s)) := by funext k; push_cast; ring
  rw [he,avg_add,avg_const,avg_mul,avg_size]
  unfold mean
  rw [← Finset.sum_erase_add s a hi]
  ring

theorem share {u b : ℝ} (hu : 1 ≤ u) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    1/(2*((u-b)+1)) ≤ 1/(2*u) - (1-2*b)/(6*u^2) := by
  have hp : 0 < u := by linarith
  have hq : 0 < u - b + 1 := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hu)]

theorem log_cost (ha : UnitRow a) (hc : Certain a s) :
    (∑ i ∈ s, a i * (1-a i) *
       avg (law a (s.erase i)) (fun k => 1/(2*((k:ℝ)+2)))) ≤
    avg (law a s) (fun k => k * log k) - mean a s * log (mean a s) := by
  have hm := certain_mean ha hc
  have hx := avg_pos_le ha hc (fun k hk =>
    entropy_cubic (show (0:ℝ) < k by exact_mod_cast hk) (show 0 < mean a s by linarith))
  simp only [avg_sub,avg_div,second,third,avg_size,avg_const] at hx
  have hh : (fun k : ℕ => (k:ℝ) * (log k - log (mean a s))) =
      (fun k : ℕ => (k:ℝ) * log k - log (mean a s) * k) := by funext k; ring
  rw [hh,avg_sub,avg_mul,avg_size,sub_self,sub_zero,mul_comm (log (mean a s))] at hx
  apply le_trans _ hx
  simp only [variance,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he := (harmonic ha (s.erase i)).trans (by
    rw [show mean a (s.erase i) = mean a s - a i from
      eq_sub_of_add_eq (Finset.sum_erase_add _ _ hi)]
    exact share hm (ha i).1 (ha i).2 :
    1 / (2 * (mean a (s.erase i) + 1)) ≤ 1/(2*mean a s) - (1-2*a i)/(6*(mean a s)^2))
  simp only [div_eq_mul_inv,one_mul] at he ⊢
  convert mul_le_mul_of_nonneg_left he (mul_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2)) using 1
  ring

end Mixed
