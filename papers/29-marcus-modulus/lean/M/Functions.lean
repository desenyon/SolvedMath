module
public import M.Integral

@[expose] public section
noncomputable section
namespace Modulus
open Real Set

def beta (x : ℝ) := 1/(x*(1+x))
def damp (x : ℝ) := exp (-beta x)
def tilt (x : ℝ) := x/(1+x)*damp x
def weight (x : ℝ) := x*(1-tilt x)
def cost (x : ℝ) := x - log (1+x)
def phi (x : ℝ) := -log (1+x) + x*(1-damp x) + tail (beta x)
def rate (x : ℝ) := tilt x / (1-tilt x)
def ordinate (x : ℝ) := 2*(phi x - (1-tilt x)*cost x)
def slope (x : ℝ) := 2 * tilt x * (1-tilt x) * cost x

variable {x : ℝ}

theorem beta_pos (hx : 0 < x) : 0 < beta x := by unfold beta; positivity
theorem damp_pos (x : ℝ) : 0 < damp x := exp_pos _
theorem tilt_pos (hx : 0 < x) : 0 < tilt x :=
  mul_pos (by positivity) (damp_pos _)
theorem damp_lt (hx : 0 < x) : damp x < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (beta_pos hx))
theorem tilt_small (hx : 0 < x) : tilt x < x/(1+x) :=
  mul_lt_of_lt_one_right (by positivity) (damp_lt hx)
theorem tilt_lt (hx : 0 < x) : tilt x < 1 :=
  (tilt_small hx).trans ((div_lt_one (by positivity)).mpr (by linarith))
theorem tilt_large (hx : 0 < x) : 1-1/(1+x)-1/(1+x)^2 ≤ tilt x := by
  have he : 1-beta x ≤ damp x := by unfold damp; linarith [add_one_le_exp (-beta x)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ x/(1+x) by positivity))
  unfold beta
  exact le_of_eq (by field_simp; ring)

theorem weight_pos (hx : 0 < x) : 0 < weight x := mul_pos hx (sub_pos.mpr (tilt_lt hx))

theorem weight_lt (hx : 0 < x) : weight x < 1 := by
  have he := tilt_large hx
  have h : x*(1-(1-1/(1+x)-1/(1+x)^2)) < 1 := by
    field_simp
    linarith
  unfold weight
  nlinarith

theorem rate_pos (hx : 0 < x) : 0 < rate x :=
  div_pos (tilt_pos hx) (sub_pos.mpr (tilt_lt hx))

theorem cost_pos (hx : 0 < x) : 0 < cost x := by
  unfold cost
  linarith [log_lt_sub_one_of_pos (show 0 < 1+x by positivity) (by linarith : 1+x ≠ 1)]

theorem beta_deriv (hx : 0 < x) :
    HasDerivAt beta (-(1+2*x)/(x*(1+x))^2) x := by
  have a := hasDerivAt_id' x
  unfold beta
  convert (hasDerivAt_const x (1:ℝ)).div (a.mul (a.const_add 1))
    (by change x*(1+x) ≠ 0; positivity) using 1
  simp only [Pi.mul_apply]
  ring

theorem damp_deriv (hx : 0 < x) :
    HasDerivAt damp (damp x*((1+2*x)/(x*(1+x))^2)) x := by
  unfold damp
  convert (beta_deriv hx).neg.exp using 1
  simp only [Pi.neg_apply]
  ring

def tiltD (x : ℝ) := damp x*(1/(1+x)^2+(1+2*x)/(x*(1+x)^3))

theorem tiltD_pos (hx : 0 < x) : 0 < tiltD x := by
  unfold tiltD damp; positivity

theorem tilt_deriv (hx : 0 < x) : HasDerivAt tilt (tiltD x) x := by
  have a := hasDerivAt_id' x
  unfold tilt tiltD
  convert (a.div (a.const_add 1) (by change 1+x ≠ 0; positivity)).mul (damp_deriv hx) using 1
  simp only [Pi.div_apply]
  field_simp; ring

theorem weight_deriv (hx : 0 < x) :
    HasDerivAt weight (1-damp x*(1+x/(1+x)^3)) x := by
  unfold weight
  convert (hasDerivAt_id' x).mul ((tilt_deriv hx).const_sub 1) using 1
  unfold tilt tiltD
  field_simp; ring

theorem cost_deriv (hx : 0 < x) : HasDerivAt cost (x/(1+x)) x := by
  have a := hasDerivAt_id' x
  unfold cost
  convert a.sub ((a.const_add 1).log (by change 1+x ≠ 0; positivity)) using 1
  field_simp; ring

theorem phi_deriv (hx : 0 < x) :
    HasDerivAt phi (x/(1+x)*(1-tilt x)) x := by
  have a := hasDerivAt_id' x
  unfold phi
  convert ((((a.const_add 1).log (by change 1+x ≠ 0; positivity)).neg).add
    (a.mul ((damp_deriv hx).const_sub 1))).add
    ((tail_deriv (beta_pos hx)).comp x (beta_deriv hx)) using 1
  · funext t; rfl
  unfold tilt damp beta
  field_simp; ring

end Modulus
