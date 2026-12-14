import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The scalar argument in Section 4 of paper 03

This file takes the two spectral estimates as hypotheses. It proves the
exponential comparison over the reals, including the two exceptional ceilings.
The proof of monotonicity follows the paper's logarithmic derivative argument.
-/

open Set Real

namespace SolvedMath.Eigenvalues.Calculus

/-- The tangent to the reciprocal function at 3/2 has integral 2/3 on [1,2].
Its graph lies strictly below the reciprocal except at the point of contact. -/
theorem tangent_log_two : (2 : ℝ) / 3 < log 2 := by
  have h :
      (∫ t : ℝ in 1..2, 4 / 3 - 4 / 9 * t) < ∫ t : ℝ in 1..2, 1 / t := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num)
    · exact (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn
    · exact continuousOn_const.div continuousOn_id (fun t ht => by
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
    · intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      apply (le_div_iff₀ ht0).2
      nlinarith [sq_nonneg (2*t - 3)]
    · exact ⟨1, by norm_num, by norm_num⟩
  have hf : Continuous (fun t : ℝ => 4 / 9 * t) := continuous_const.mul continuous_id'
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable 1 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_one_div_of_pos (by norm_num) (by norm_num)] at h
  norm_num [smul_eq_mul] at h
  exact h

/-- Logarithmic derivative of the ratio in the manuscript. -/
theorem log_ratio_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => √(t+1) * log 2 - log t)
      (log 2 / (2 * √(x+1)) - 1 / x) x := by
  have h := ((((hasDerivAt_id' x).add_const 1).sqrt (by dsimp; positivity)).mul_const
    (log 2)).sub (Real.hasDerivAt_log hx.ne')
  convert h using 1
  ring

/-- For x ≥ 11 the derivative is positive since x² > 9(x+1). -/
theorem log_ratio_slope_pos (x : ℝ) (hx : 11 ≤ x) :
    0 < log 2 / (2 * √(x+1)) - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hs : √(x+1) < x / 3 := by
    apply (Real.sqrt_lt' (by positivity : 0 < x / 3)).2
    nlinarith [sq_nonneg (x - 11)]
  rw [sub_pos, div_lt_div_iff₀ hx0 (by positivity)]
  linarith [mul_lt_mul_of_pos_left tangent_log_two hx0]

/-- The real-variable monotonicity assertion of Section 4. -/
theorem ratio_strictMono :
    StrictMonoOn (fun x : ℝ => (2 : ℝ) ^ √(x+1) / x) (Ici 11) := by
  have hlog : StrictMonoOn (fun x : ℝ => √(x+1) * log 2 - log x) (Ici 11) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      exact (log_ratio_derivative x (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt
    · intro x hx
      have h : 11 ≤ x := interior_subset hx
      rw [(log_ratio_derivative x (by linarith)).deriv]
      exact log_ratio_slope_pos x h
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 11) hx
  have hy0 := hx0.trans hxy
  change (2 : ℝ) ^ √(x+1) / x < (2 : ℝ) ^ √(y+1) / y
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) hx0.ne', Real.log_div (by positivity) hy0.ne',
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  exact hlog hx hy hxy

/-- A rational exponent p/s can be checked by exact powers and a square. -/
theorem rational_bound {u v : ℝ} (p s : ℕ) (hs : 0 < s)
    (hp : u ^ s ≤ (2 : ℝ) ^ p) (hv : ((p : ℝ) / s) ^ 2 ≤ v) :
    u ≤ (2 : ℝ) ^ √v := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  calc
    u ≤ (2 : ℝ) ^ ((p : ℝ) / s) := by
      apply le_of_pow_le_pow_left₀ hs.ne' (by positivity)
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hs',
          Real.rpow_natCast]
      exact hp
    _ ≤ (2 : ℝ) ^ √v :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.le_sqrt_of_sq_le hv)

/-- At x = 11 the witness 45/13 starts the increasing-ratio argument. -/
theorem real_tail (x : ℝ) (hx : 11 ≤ x) : x ≤ (2 : ℝ) ^ √(x+1) := by
  have h11 : (11 : ℝ) ≤ (2 : ℝ) ^ √(11+1) := by
    apply rational_bound 45 13 <;> norm_num
  have hm : (2 : ℝ) ^ √(11+1) / 11 ≤ (2 : ℝ) ^ √(x+1) / x :=
    ratio_strictMono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hx0 : 0 < x := by linarith
  exact (one_le_div hx0).mp (((one_le_div (by norm_num : (0 : ℝ) < 11)).mpr h11).trans hm)

/-- Ordinary positive ceilings, including the finite rational comparisons. -/
theorem ordinary_bound (k : ℕ) (hk : 1 ≤ k) (h9 : k ≠ 9) (h10 : k ≠ 10) :
    (k : ℝ) ≤ (2 : ℝ) ^ √((k : ℝ)+1) := by
  by_cases h : 11 ≤ k
  · exact real_tail k (by exact_mod_cast h)
  have h8 : k ≤ 8 := by omega
  interval_cases k
  · apply rational_bound 1 1 <;> norm_num
  · apply rational_bound 1 1 <;> norm_num
  · apply rational_bound 2 1 <;> norm_num
  · apply rational_bound 2 1 <;> norm_num
  · apply rational_bound 7 3 <;> norm_num
  · apply rational_bound 13 5 <;> norm_num
  · apply rational_bound 31 11 <;> norm_num
  · apply rational_bound 3 1 <;> norm_num

set_option exponentiation.threshold 512 in
/-- The two rows in the exceptional-ceiling table of Section 4. -/
theorem exceptional_bounds (k : ℕ) (h : k = 9 ∨ k = 10) :
    (k : ℝ) - 1/20 ≤ (2 : ℝ) ^ √((k : ℝ)+1) ∧
    (k : ℝ) ≤ (2 : ℝ) ^ √((k : ℝ)+1+1/20) := by
  rcases h with rfl | rfl
  · constructor
    · apply rational_bound 117 37 <;> norm_num
    · apply rational_bound 317 100 <;> norm_num
  · constructor
    · apply rational_bound 63 19 <;> norm_num
    · apply rational_bound 103 31 <;> norm_num

/-- The scalar implication of the corollary. For positive l the first hypothesis
is the ceiling estimate (1), and the second is the first part of Theorem 1.
For nonpositive l neither input is used. -/
theorem exponential_bound (l μ : ℝ)
    (ceiling : 0 < l → (⌈l⌉₊ : ℝ) + 1 ≤ μ)
    (gap : 3 ≤ ⌈l⌉₊ → (⌈l⌉₊ : ℝ) - 1 / (2 * (⌈l⌉₊ : ℝ)) < l →
      (⌈l⌉₊ : ℝ) + 1 + 1 / (2 * (⌈l⌉₊ : ℝ)) ≤ μ) :
    l ≤ (2 : ℝ) ^ √μ := by
  by_cases hl : 0 < l
  · let k := ⌈l⌉₊
    have hlk : l ≤ (k : ℝ) := Nat.le_ceil l
    have hk : 1 ≤ k := Nat.ceil_pos.mpr hl
    have base : (k : ℝ) + 1 ≤ μ := ceiling hl
    have lift : ∀ {z : ℝ}, z ≤ μ → (2 : ℝ) ^ √z ≤ (2 : ℝ) ^ √μ :=
      fun h => Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.sqrt_le_sqrt h)
    by_cases he : k = 9 ∨ k = 10
    · obtain ⟨left, right⟩ := exceptional_bounds k he
      have hc : (1 : ℝ)/20 ≤ 1/(2*(k : ℝ)) := by
        rcases he with h | h <;> rw [h] <;> norm_num
      by_cases hlo : l ≤ (k : ℝ) - 1/(2*(k : ℝ))
      · exact (show l ≤ (k : ℝ) - 1/20 by linarith).trans (left.trans (lift base))
      · have hb : (k : ℝ) + 1 + 1/(2*(k : ℝ)) ≤ μ :=
          gap (show 3 ≤ k by omega) (lt_of_not_ge hlo)
        exact hlk.trans (right.trans (lift (by linarith)))
    · exact hlk.trans ((ordinary_bound k hk (by omega) (by omega)).trans (lift base))
  · exact (le_of_not_gt hl).trans (by positivity)

end SolvedMath.Eigenvalues.Calculus
