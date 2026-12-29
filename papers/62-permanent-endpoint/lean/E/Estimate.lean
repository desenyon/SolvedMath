module
public import E.Rate

@[expose] public section
noncomputable section
namespace Expo.Rate
open Real
variable {l c x s W K t : ℝ}

theorem factor (h : Rate l c x s W K t) :
    level x s ≤ (1-fine x)*(1-1/x^2) := by
  have a := mul_nonneg (fine_pos h.xp).le (show 0 ≤ 1/x^2 by positivity)
  have b := div_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sqrt_nonneg s)
  unfold level
  unfold fine at *
  simp only [div_eq_mul_inv] at *
  linarith only [a,b,inv_nonneg.mpr (sq_nonneg x)]

theorem linear (h : Rate l c x s W K t) (hs : 1000 < s) (low : s ≤ K) :
    1-(1-1/x^2)*(l*(1-fine x))*(s-2*√s) ≤ stay l c x s W := by
  rw [stay,ite_eq_right (not_le.mpr hs),speed,ite_eq_right (not_le.mpr (h.early low))]
  have b := (level_range h.thick hs).1
  have p := h.ps
  have lp := h.lp
  have a : 0 < level x s := by linarith
  apply le_trans (b:=1-l*s*level x s)
  swap
  · rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (l*s*level x s)]
  have m := mul_nonneg (fine_pos h.xp).le (show 0 ≤ 1/x^2 by positivity)
  have z : (1-1/x^2)*(1-fine x) ≤ 1 :=
    (mul_le_of_le_one_left (by linarith [fine_max h.thick]) (sub_le_self 1 (by positivity))).trans (sub_le_self _ (fine_pos h.xp).le)
  have u : (4/√s)*s = 4*√s := by
    have sp := sqrt_pos.mpr p
    field_simp
    rw [sq_sqrt p.le]
  have d : level x s + 4/√s ≤ (1-1/x^2)*(1-fine x) := by
    unfold level
    unfold fine at *
    simp only [div_eq_mul_inv] at *
    linarith only [m,inv_nonneg.mpr (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_right d (mul_pos lp p).le,
    mul_le_mul_of_nonneg_right z (mul_nonneg lp.le (sqrt_nonneg s)),
    congrArg (l * ·) u,mul_nonneg lp.le (sqrt_nonneg s)]

theorem medium (h : Rate l c x s W K t) (high : K < s) (hw : 2 < W) :
    exp (-(l*(1-fine x)*(1-1/x^2))*s) ≤ stay l c x s W := by
  have a := h.kp.trans_lt high
  rw [stay,ite_eq_right (not_le.mpr a),speed,ite_eq_right (not_le.mpr hw),neg_mul,exp_neg,← one_div]
  have b : 0 < level x s := by linarith [(level_range h.thick a).1]
  have d := mul_pos h.lp h.ps
  apply one_div_le_one_div_of_le (by linarith [mul_pos d b])
  apply le_trans _ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left h.factor d.le]
