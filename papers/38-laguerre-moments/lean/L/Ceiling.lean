module
public import L.Tangent
@[expose] public section
noncomputable section
namespace Lag.Cert
open Real

variable {A M V t R D r h v X : ℝ}
theorem cap_bound (hA : 0 < A) (hX : M^2=A^2+X) (hB : X ≤ 2*h*A^2) :
    M ≤ (1+h)*A := by
  apply le_of_mul_le_mul_left _ hA
  nlinarith [sq_nonneg (M-A)]

theorem tilt_bound (hA : 0 < A) (hM : A ≤ M) (hh : 0 ≤ h) (hm : M ≤ (1+h)*A) :
    yield5 M ≤ tilt A M * (1+h)^3 * yield5 A := by
  have hP := hA.trans_le hM
  have hf := (tilt_range hA hM).1
  have h₁ : √M ≤ tilt A M * (1+h) * √A := by
    have ht : M * tilt A M ^ 2 = (M+A)/2 := by
      rw [tilt,sq_sqrt (by positivity)]
      field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hP.le,mul_pow,mul_pow,sq_sqrt hA.le]
    apply le_of_mul_le_mul_left _ hP
    have hu := (sq_le_sq₀ hP.le (by positivity)).mpr hm
    have hv : A ≤ M * tilt A M ^ 2 := by linarith
    rw [mul_pow] at hu
    nlinarith only [hu,mul_le_mul_of_nonneg_right hv
      (show 0 ≤ (1+h)^2*A by positivity)]
  have h₂ := (sq_le_sq₀ hP.le (by positivity)).mpr hm
  unfold yield5
  refine (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans_eq ?_
  ring

theorem root_bound (hA : 0 < A) (hr : 0 < r) : √A ≤ (r+A/r)/2 := by
  apply le_of_mul_le_mul_right _ hr
  rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ hr.ne']
  nlinarith [sq_nonneg (r-√A),sq_sqrt hA.le]

theorem fee_bound (hA : 0 < A) (hV : 0 < V) (hr : 0 < r)
    (hv : 0 ≤ v) (ha : A ≤ v^2*V) :
    fee V * yield5 A ≤ (3/40)*A^2*((r+A/r)/2+v/V) := by
  have h₁ := root_bound hA hr
  have h₂ : √A ≤ v * √V := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt hV.le]
    exact ha
  have h₃ : √A/(V*√V) ≤ v/V := by
    rw [div_le_div_iff₀ (by positivity) hV,mul_left_comm v,mul_comm V]
    exact mul_le_mul_of_nonneg_right h₂ hV.le
  rw [fee,yield5,show (3/40:ℝ) * (1+1/(V*√V)) * (A^2 * √A) =
     (3/40)*A^2*(√A+√A/(V*√V)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (by positivity)

def Lower (t A X R D V r v h : ℝ) : Prop :=
  X ≤ 2*h*A^2 ∧ A ≤ v^2*V ∧
  (1-2*t)*(1+h)^3*(3/40)*A^2*((r+A/r)/2+v/V) ≤ (1-h)*R*A+lower D

theorem Lower.prove (hc : Lower t A X R D V r v h) (hA : 0 < A)
    (hM : A ≤ M) (hX : M^2=A^2+X) (hV : 0 < V) (ht : 2*t ≤ 1)
    (hR : 0 ≤ R) (hr : 0 < r) (hv : 0 ≤ v) (hh : 0 ≤ h) :
    Target t A M R D V := by
  have hm := cap_bound hA hX hc.1
  have hf := (tilt_range hA hM).1
  have hg := fee_bound hA hV hr hv hc.2.1
  have hp : 0 ≤ 1-2*t := sub_nonneg.mpr ht
  have hfee : 0 ≤ fee V := by unfold fee;positivity
  unfold Target
  refine (mul_le_mul_of_nonneg_left (tilt_bound hA hM hh hm)
    (mul_nonneg hp hfee)).trans ?_
  rw [show (1-2*t)*fee V*(tilt A M*(1+h)^3*yield5 A) =
    tilt A M*((1-2*t)*(1+h)^3*(fee V*yield5 A)) by ring]
  apply mul_le_mul_of_nonneg_left _ hf.le
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (1-2*t)*(1+h)^3)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  refine hc.2.2.trans (add_le_add ?_ (lower_le hA hM D))
  nlinarith only [mul_le_mul_of_nonneg_left hm hR]

end Lag.Cert
