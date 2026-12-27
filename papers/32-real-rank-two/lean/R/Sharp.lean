module
public import R.Exact
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
noncomputable section
namespace Plane
open Real
def sharp : ℝ := (1+√7)/6

theorem sharp_sq : 6 * sharp^2 = 2 * sharp + 1 := by
  unfold sharp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]

theorem sharp_range : (lo:ℝ) ≤ d*sharp ∧ (d:ℝ)*sharp ≤ (lo:ℝ)+1 := by
  unfold lo d sharp
  push_cast
  have a : (26457513110:ℝ)/10000000000 ≤ √7 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have b : √7 ≤ (26457513116:ℝ)/10000000000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  constructor <;> linarith

theorem sharp_lo : 3/5 ≤ sharp := by
  have h := sharp_range.1
  norm_num [lo,d] at h
  linarith

theorem sharp_hi : sharp ≤ 61/100 := by
  have h := sharp_range.2
  norm_num [lo,d] at h
  linarith

theorem sharp_pos : 0 < sharp := by linarith [sharp_lo]

theorem sf_eq (n : ℕ) : sf n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ,←ih]; rfl

def hc (n : ℕ) : ℝ := (hh n).1 + (hh n).2 * sharp
theorem hc3 : hc 3 = 6-12*sharp := by
  have e : hh 3 = (6,-12) := by decide
  rw [hc,e]
  push_cast
  ring

theorem hc_step {n : ℕ} (hn : 3 ≤ n) :
    sharp * hc (n+1) = hc n + (((n:ℝ)-1)*sharp-1)*n.factorial := by
  have e : hh (n+1) = ((hh n).2 - 2*((hh n).1-sf n)+(n-1:ℕ)*sf n,6*((hh n).1-sf n)) := by
    change (if n < 2 then _ else if n = 2 then _ else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  rw [hc,hc,e,sf_eq]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  linear_combination ((hh n).1-(n.factorial:ℝ)) * sharp_sq

theorem hc_bound (n : ℕ) : |hc n| ≤ n.factorial := by
  induction n with
  | zero => norm_num [hc,show hh 0 = (0,0) by decide]
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · have m : (3:ℝ) ≤ n := by exact_mod_cast hn
      have b : 0 ≤ ((n:ℝ)-1)*sharp-1 := by nlinarith [sharp_lo]
      apply le_of_mul_le_mul_left _ sharp_pos
      rw [←abs_of_pos sharp_pos,←abs_mul,hc_step hn,Nat.factorial_succ]
      push_cast
      rw [abs_of_pos sharp_pos]
      have f : (0:ℝ) ≤ n.factorial := by positivity
      have p := mul_nonneg b f
      rw [abs_le] at *
      constructor <;> nlinarith [mul_nonneg sharp_pos.le f, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg sharp_pos.le f)]
    · interval_cases n
      · norm_num [hc,show hh 1 = (0,0) by decide]
      · norm_num [hc,show hh 2 = (0,0) by decide]
      · rw [hc3,abs_le]; norm_num [Nat.factorial]; constructor <;> linarith [sharp_lo,sharp_hi]
end Plane
