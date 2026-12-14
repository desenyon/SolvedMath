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

/- Paper 03, Section 4. Targets only. See ExponentialBound.lean for the proofs. -/

open Set Real

namespace SolvedMath.Eigenvalues.Calculus

theorem tangent_log_two : (2 : ℝ) / 3 < log 2 := by sorry

theorem log_ratio_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => √(t+1) * log 2 - log t)
      (log 2 / (2 * √(x+1)) - 1 / x) x := by sorry

theorem log_ratio_slope_pos (x : ℝ) (hx : 11 ≤ x) :
    0 < log 2 / (2 * √(x+1)) - 1 / x := by sorry

theorem ratio_strictMono :
    StrictMonoOn (fun x : ℝ => (2 : ℝ) ^ √(x+1) / x) (Ici 11) := by sorry

theorem rational_bound {u v : ℝ} (p s : ℕ) (hs : 0 < s)
    (hp : u ^ s ≤ (2 : ℝ) ^ p) (hv : ((p : ℝ) / s) ^ 2 ≤ v) :
    u ≤ (2 : ℝ) ^ √v := by sorry

theorem real_tail (x : ℝ) (hx : 11 ≤ x) : x ≤ (2 : ℝ) ^ √(x+1) := by sorry

theorem ordinary_bound (k : ℕ) (hk : 1 ≤ k) (h9 : k ≠ 9) (h10 : k ≠ 10) :
    (k : ℝ) ≤ (2 : ℝ) ^ √((k : ℝ)+1) := by sorry

theorem exceptional_bounds (k : ℕ) (h : k = 9 ∨ k = 10) :
    (k : ℝ) - 1/20 ≤ (2 : ℝ) ^ √((k : ℝ)+1) ∧
    (k : ℝ) ≤ (2 : ℝ) ^ √((k : ℝ)+1+1/20) := by sorry

theorem exponential_bound (l μ : ℝ)
    (ceiling : 0 < l → (⌈l⌉₊ : ℝ) + 1 ≤ μ)
    (gap : 3 ≤ ⌈l⌉₊ → (⌈l⌉₊ : ℝ) - 1 / (2 * (⌈l⌉₊ : ℝ)) < l →
      (⌈l⌉₊ : ℝ) + 1 + 1 / (2 * (⌈l⌉₊ : ℝ)) ≤ μ) :
    l ≤ (2 : ℝ) ^ √μ := by sorry

end SolvedMath.Eigenvalues.Calculus
