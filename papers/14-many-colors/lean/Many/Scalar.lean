import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A smooth majorant for the cost of exposing a prescribed degree sequence. -/
noncomputable section
namespace Many
open Real

def g (d : ℕ) : ℝ := d + 3 + 3 * log ((d:ℝ)+1)
def f (d : ℕ) := log (g d) - 1
def p (d : ℕ) := 1 / g (d-1)

lemma g_lo (d : ℕ) : (d:ℝ) + 3 ≤ g d :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (log_nonneg (by simp)))
lemma g_pos (d : ℕ) : 0 < g d :=
  lt_of_lt_of_le (by positivity) (g_lo d)

lemma rise (d : ℕ) : 1 + 1 / ((d:ℝ)+2) ≤ g (d+1) - g d := by
  have a : 0 < (d:ℝ)+1 := by positivity
  have b : 0 < (d:ℝ)+2 := by positivity
  have z := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at z
  have h : 1 / ((d:ℝ)+2) = 1 - ((d:ℝ)+1)/((d:ℝ)+2) := by field_simp; ring
  unfold g
  push_cast
  rw [show (d:ℝ)+1+1 = d+2 by ring]
  linarith [one_div_pos.mpr b]

lemma gain (d : ℕ) : 1 / g d ≤ f (d+1) - f d := by
  have a := g_pos d
  have b := g_pos (d+1)
  have u : 0 < (d:ℝ)+2 := by positivity
  have v : 0 < g d - 1 := by linarith [g_lo d]
  have w := one_div_le_one_div_of_le u (show (d:ℝ)+2 ≤ g d - 1 by linarith [g_lo d])
  have t := (div_le_iff₀ v).mp (show 1/(g d-1) ≤ g (d+1)-g d-1 by linarith [rise d])
  have z := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at z
  have q : 1 / g d ≤ 1 - g d / g (d+1) := by
    field_simp
    nlinarith
  unfold f
  linarith

lemma slope {d e : ℕ} (h : e ≤ d) :
    ((d:ℝ) - e) * p d ≤ f d - f e := by
  induction d with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|a
    · simp
    have he : e ≤ d := Nat.le_of_lt_succ a
    have gm : g (d-1) ≤ g d := by
      cases d with
      | zero => simp
      | succ i =>
        simp only [Nat.add_sub_cancel]
        linarith [rise i, show 0 < 1/((i:ℝ)+2) by positivity]
    have l := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (g_pos _) gm)
      (show 0 ≤ (d:ℝ) - e by exact sub_nonneg.mpr (by exact_mod_cast he))
    simp only [p,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have m := ih he
    unfold p at m
    linarith [gain d]

lemma tangent {d : ℕ} {D : ℝ} (hD : 0 < D) (hd : (d:ℝ) ≤ D) :
    f d ≤ log D - 1 + (3+3*log (D+1))/D - (D-d)/D := by
  have t := log_le_sub_one_of_pos (div_pos (g_pos d) hD)
  rw [log_div (g_pos d).ne' hD.ne'] at t
  have h := div_le_div_of_nonneg_right
    (show g d ≤ (d:ℝ) + 3 + 3*log (D+1) by
      unfold g
      linarith [log_le_log (by positivity : 0 < (d:ℝ)+1) (add_le_add_left hd 1)]) hD.le
  unfold f
  rw [sub_div D, div_self hD.ne']
  rw [add_div, add_div] at h
  rw [add_div (3:ℝ)]
  linarith

def price (d : ℕ) (t : ℝ) := exp (-(f (d-1) + t)/2)

lemma pair (d e : ℕ) (s t : ℝ) :
    price d s * price e t ≤
      (p e * exp (1-s) + p d * exp (1-t))/2 := by
  let x := price e s
  let y := price d t
  have h (a : ℕ) (u : ℝ) : price a u ^ 2 = p a * exp (1-u) := by
    rw [price,sq,← exp_add,f,
      show -(log (g (a-1))-1+u)/2 + -(log (g (a-1))-1+u)/2 =
        -log (g (a-1)) + (1-u) by ring,exp_add,exp_neg,exp_log (g_pos _),p,one_div]
  have m : price d s * price e t = x * y := by
    unfold x y price
    rw [← exp_add,← exp_add];congr 1;ring
  rw [m,← h,← h]
  change x*y ≤ (x^2+y^2)/2
  nlinarith [sq_nonneg (x-y)]

lemma mass (t : ℝ) : t * exp (1-t) ≤ 1 := by
  rw [show 1-t = -(t-1) by ring,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (t-1)]
end Many
