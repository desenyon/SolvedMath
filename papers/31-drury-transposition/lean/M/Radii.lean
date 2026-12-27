module
public import M.Bound

@[expose] public section
noncomputable section
namespace Transposition
open Real MeasureTheory Finset Modulus

variable {I : Type} [Fintype I] {a : I → ℂ}

theorem capped_step (d : I → ℝ) (hd : ∀ i, 0 < d i)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    capped t d ≤ capped u d + (1/t - 1/u) * jumps u d := by
  unfold capped jumps
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => cap_step (hd i) ht htu

theorem capped_end (d : I → ℝ) {n : ℝ} (hn : 0 < n) (h : Fintype.card I ≤ n) :
    capped n d ≤ 1 + 1/n * jumps n d := by
  unfold capped jumps
  refine (sum_le_sum (s:=univ) fun i _ => cap_le (d:=d i) hn).trans ?_
  rw [←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,add_div]
  have e := (div_le_one hn).mpr h
  rw [one_div,inv_mul_eq_div]; exact add_le_add e le_rfl

theorem cap_last (hi : Integrable (mass (roots a))) {n : ℝ} (hn : 0 < n)
    (h : Fintype.card I ≤ n) :
    Bound (fun z => mass (roots a) z * capped n (gaps a z)) (2 * ∫ z, mass (roots a) z) := by
  apply ((Bound.direct hi).add ((jumps_bound a hi hn).scale
    (by positivity : 0 ≤ 1/n))).mono
  · filter_upwards with z
    have v := mul_le_mul_of_nonneg_left (capped_end (gaps a z) hn h) (mass_pos (roots a) z)
    linarith only [v]
  · exact le_of_eq (by field_simp; ring)

theorem cap_cost {t : ℝ} (ht : 0 < t) (n : ℝ) :
    (log n - log (t+1) + 2 + 1/(t+1)) + (1/t-1/(t+1))*(t+1) ≤
    log n - log t + 2 + 1/t := by
  have hu : 0 < t+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos ht hu)
  rw [log_div ht.ne' hu.ne',show t/(t+1) = 1-1/(t+1) by field_simp; ring] at h
  rw [show (1/t-1/(t+1))*(t+1) = 1/t by field_simp; ring]
  linarith

theorem cap_bound (hi : Integrable (mass (roots a))) {k n : ℕ}
    (h : Fintype.card I ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Bound (fun z => mass (roots a) z * capped k (gaps a z))
      ((log n - log k + 2 + 1/(k:ℝ)) * ∫ z, mass (roots a) z) := by
  have hp : 0 ≤ ∫ z, mass (roots a) z := integral_nonneg (mass_pos _)
  induction hkn using Nat.decreasingInduction with
  | self =>
    have hn : 0 < (n:ℝ) := by exact_mod_cast hk
    apply (cap_last hi hn (by exact_mod_cast h)).mono (Filter.Eventually.of_forall fun _ => le_rfl)
    apply mul_le_mul_of_nonneg_right _ hp
    linarith [show 0 < 1/(n:ℝ) by positivity]
  | of_succ k _ ih =>
    have ht : 0 < (k:ℝ) := by exact_mod_cast hk
    have hu : (k:ℝ) ≤ ↑(k+1) := by push_cast; linarith
    have hs := sub_nonneg.mpr (one_div_le_one_div_of_le ht hu)
    apply ((ih (by omega)).add ((jumps_bound a hi (ht.trans_le hu)).scale hs)).mono
    · filter_upwards [gaps_ae a] with z hd
      have v := mul_le_mul_of_nonneg_left (capped_step _ hd ht hu) (mass_pos (roots a) z)
      linarith only [v]
    · rw [←mul_assoc,←add_mul]
      apply mul_le_mul_of_nonneg_right _ hp
      push_cast
      exact cap_cost ht n

end Transposition
