module
public import M.Floor

@[expose] public section
noncomputable section
namespace Bases
open Real Set Modulus
variable {x y r s : ℝ}

theorem phi_log (hx : 0 < x) : log (1+x) - x/(1+x) ≤ phi x := by
  let f := fun t => phi t - log (1+t) + t/(1+t)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (t/(1+t)*(t/(1+t)-tilt t)) t := by
    have a := hasDerivAt_id' t
    have h : 1+t ≠ 0 := by positivity
    unfold f
    convert ((phi_deriv ht).sub ((a.const_add 1).log h)).add
      (a.div (a.const_add 1) h) using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := inc (convex_Ioi _) hd
    (fun t ht => mul_nonneg (by have : 0 < t := ht; positivity) (sub_nonneg.mpr (tilt_small ht).le))
  suffices 0 ≤ f x by unfold f at this; linarith
  by_contra! h
  let t := min x (-f x / 3)
  have ht : 0 < t := lt_min hx (by linarith)
  have e := hm ht hx (min_le_left _ _)
  have a : -2*t ≤ f t := by
    unfold f
    have hl := log_le_sub_one_of_pos (show 0 < 1+t by positivity)
    have hq : 0 ≤ t/(1+t) := by positivity
    unfold phi
    linarith [tail_nonneg (beta_pos ht),mul_nonneg ht.le (sub_nonneg.mpr (damp_lt ht).le)]
  linarith [show t ≤ -f x / 3 from min_le_right _ _]

theorem growth (hr : 0 < r) : 2*log (1+r) - 4 ≤ lower r := by
  have h : cost r ≤ r := by
    unfold cost
    linarith [log_nonneg (show 1 ≤ 1+r by linarith)]
  have a := div_le_div_of_nonneg_right h (show 0 ≤ 1+r by positivity)
  have b : r/(1+r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith [optimum hr hr,phi_log hr]

theorem lower_mono (hx : 0 < x) (hxy : x ≤ y) : lower x ≤ lower y := by
  have a := scale_pos hx
  have b := rate_times a
  rw [rate_scale hx] at b
  have e : cost (scale x)/(1+x) = (1-tilt (scale x))*cost (scale x) := by
    rw [div_eq_iff (by positivity : 1+x ≠ 0)]
    linear_combination -cost (scale x)*b
  have c := div_le_div_of_nonneg_left (cost_pos a).le
    (by positivity : 0 < 1+x) (show 1+x ≤ 1+y by linarith)
  rw [e] at c
  have d := optimum a (hx.trans_le hxy)
  change 2*(phi (scale x) - (1-tilt (scale x))*cost (scale x)) ≤ _
  linarith

theorem lower_nn (hr : 0 < r) : 0 ≤ lower r := by
  have a : 0 < min r (1/10) := by positivity
  exact le_trans (by positivity : 0 ≤ (min r (1/10))^2/2)
    ((small_lower a (min_le_right _ _)).le.trans (lower_mono a (min_le_left _ _)))

theorem lower_plateau (h : 1/10 ≤ r) : 1/200 ≤ lower r := by
  have a := small_lower (show (0:ℝ) < 1/10 by norm_num) le_rfl
  linarith [lower_mono (show (0:ℝ) < 1/10 by norm_num) h]

end Bases
