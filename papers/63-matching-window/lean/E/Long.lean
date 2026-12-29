module
public import E.Estimate

@[expose] public section
noncomputable section
namespace Expo.Rate
open Real
variable {l c x s W K t j : ℝ}

theorem floor_rate (hx : 1000 ≤ x) : 9/10 ≤ (1-10/x)^2 := by
  have p : 0 < x := by linarith
  have h : 10/x ≤ 1/100 := by rw [div_le_iff₀ p];linarith
  nlinarith [sq_nonneg (10/x)]

theorem expo (h : Rate l c x s W K t) (high : K < s) (hj : s/2 ≤ j) :
    exp (-((10/x)^2/8)*j) ≤ t := by
  apply le_trans _ (h.tail high)
  have hp := h.xp
  have d : (1/x^2)^2 ≤ (10/x)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    linarith [h.thick]
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul (by linarith) hj (half_pos h.ps).le (by positivity)

theorem distant (h : Rate l c x s W K t) (high : K < s) (hw : 2 < W) (hl : 1 < l*s) :
    exp (-(l*(1-10/x)^2)*s) ≤ stay l c x s W := by
  have a := h.kp.trans_lt high
  rw [stay,ite_eq_right (not_le.mpr a),speed,ite_eq_right (not_le.mpr hw),neg_mul,exp_neg,← one_div]
  obtain ⟨b,z⟩ := level_range h.thick a
  have p := mul_pos h.lp h.ps
  apply one_div_le_one_div_of_le (by linarith [mul_le_mul_of_nonneg_left b p.le])
  have m := mul_le_mul_of_nonneg_left (floor_rate h.thick) p.le
  have g := pow_le_pow_left₀ (by linarith [p] : 0 ≤ l*s*(9/20)+1)
    (add_one_le_exp (l*s*(9/20))) 2
  rw [pow_two (exp _),← exp_add] at g
  apply le_trans _ (exp_le_exp.mpr (show l*s*(9/20)+l*s*(9/20) ≤ l*(1-10/x)^2*s by linarith only [m]))
  linarith only [g,hl,mul_le_mul_of_nonneg_left z p.le,mul_le_mul_of_nonneg_right hl.le p.le]

theorem boost (h : Rate l c x s W K t) (hw : W ≤ 2) (hj : s/2 ≤ j) :
    exp (-(l*(1000/W)*(1-10/x)^2)*j) ≤ stay l c x s W := by
  have a := h.kp.trans_lt (lt_of_not_ge (fun he => not_le.mpr (h.early he) hw))
  rw [stay,ite_eq_right (not_le.mpr a),speed,ite_eq_left hw,neg_mul,exp_neg,← one_div]
  have p := h.lp
  have q := h.ps
  have w := h.wp
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (add_one_le_exp _)
  have e := mul_le_mul (floor_rate h.thick) hj (half_pos q).le (sq_nonneg _)
  simp only [div_eq_mul_inv _ W]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ l*W⁻¹ by positivity),
    show 0 ≤ l*s*W⁻¹ by positivity]
