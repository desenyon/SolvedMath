import Frontiers.Palette
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! Discrete optimization of the full sequence defining D_q. -/
noncomputable section
namespace Palette
open Real
def term (q s : ℕ) := ((q+s-1).choose s : ℝ) / (√(q:ℝ))^s
def peak (q : ℕ) := ⌈√(q:ℝ)⌉₊

lemma term_pos {q : ℕ} (h : 2 ≤ q) (s : ℕ) : 0 < term q s := by
  have z := Nat.choose_pos (show s ≤ q+s-1 by omega)
  have p : 0 < q := by omega
  unfold term;positivity

lemma term_delta {q : ℕ} (h : 2 ≤ q) (s : ℕ) :
    (term q (s+1) - term q s)*(((s:ℝ)+1)*√(q:ℝ)) =
      term q s * (√(q:ℝ)-1) * (√(q:ℝ)-s) := by
  have hv := Nat.succ_mul_choose_eq (q+s-1) s
  rw [show (q+s-1).succ = q+s by omega] at hv
  have e : ((q+s).choose (s+1) : ℝ)*((s:ℝ)+1) =
      ((q:ℝ)+s)*((q+s-1).choose s:ℝ) := by exact_mod_cast hv.symm
  have a : 0 < q := by omega
  have r : 0 < √(q:ℝ) := by positivity
  have f : (√(q:ℝ)-1) * (√(q:ℝ)-s) = q+s-((s:ℝ)+1)*√(q:ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)]
  rw [mul_assoc,f,term,term,show q+(s+1)-1 = q+s by omega,pow_succ]
  field_simp
  linear_combination (√(q:ℝ)^s * √(q:ℝ) * √(q:ℝ)^s) * e

theorem step_sign {q : ℕ} (h : 2 ≤ q) (s : ℕ) :
    (term q s < term q (s+1) ↔ (s:ℝ) < √(q:ℝ)) ∧
    (term q s = term q (s+1) ↔ (s:ℝ) = √(q:ℝ)) := by
  have a : 1 < √(q:ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num;exact_mod_cast h)
  have p := mul_pos (term_pos h s) (sub_pos.mpr a)
  have b : 0 < ((s:ℝ)+1)*√(q:ℝ) := mul_pos (by positivity) (by linarith)
  constructor
  · rw [← sub_pos,← mul_pos_iff_of_pos_right b,term_delta h,mul_pos_iff_of_pos_left p,sub_pos]
  rw [eq_comm,← sub_eq_zero,← mul_eq_zero_iff_right b.ne',term_delta h,
    mul_eq_zero_iff_left p.ne',sub_eq_zero,eq_comm]

theorem peak_max {q : ℕ} (h : 2 ≤ q) (s : ℕ) : term q s ≤ term q (peak q) := by
  rcases le_total s (peak q) with l|l
  · suffices ∀ n, n ≤ peak q → term q s ≤ term q (s + (n-s)) from by
      simpa [Nat.add_sub_of_le l] using this (peak q) le_rfl
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases b : n < s
      · simp [Nat.sub_eq_zero_of_le (show n+1 ≤ s by omega)]
      have c := ih (by omega)
      rw [Nat.add_sub_of_le (by omega : s ≤ n)] at c
      rw [Nat.add_sub_of_le (by omega : s ≤ n+1)]
      exact c.trans ((step_sign h n).1.mpr (Nat.lt_ceil.mp hn)).le
  induction s, l using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    have b := Nat.ceil_le.mp hs
    exact (not_lt.mp (mt (step_sign h s).1.mp (not_lt.mpr b))).trans ih
end Palette
