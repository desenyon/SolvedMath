module
public import L.Ceiling
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex

theorem sqrt_square (z : ℂ) : z.sqrt^2 = z := by
  simpa only [Complex.sqrt,Nat.cast_ofNat] using cpow_nat_inv_pow z (show (2:ℕ) ≠ 0 by decide)

theorem sqrt_normSq (z : ℂ) : normSq z.sqrt = ‖z‖ := by
  rw [normSq_eq_norm_sq,←norm_pow,sqrt_square]

theorem sqrt_re (z : ℂ) : z.sqrt.re = √((‖z‖+z.re)/2) := cpow_inv_two_re z

theorem sqrt_re_pos {z : ℂ} (h : 0 < z.re) : 0 < z.sqrt.re := by rw [sqrt_re];positivity

theorem sqrt_nonzero {z : ℂ} (h : 0 < z.re) : z.sqrt ≠ 0 :=
  fun e => (sqrt_re_pos h).ne' (by rw [e,zero_re])

theorem sqrt_components (z : ℂ) :
    z.sqrt.re*z.sqrt.re-z.sqrt.im*z.sqrt.im=z.re ∧
    2*z.sqrt.re*z.sqrt.im=z.im ∧
    z.sqrt.re*z.sqrt.re+z.sqrt.im*z.sqrt.im=‖z‖ := by
  have e := sqrt_square z
  rw [sq] at e
  refine ⟨(mul_re _ _).symm.trans (congrArg re e),?_,(normSq_apply _).symm.trans (sqrt_normSq z)⟩
  have h := congrArg im e
  rw [mul_im] at h
  linarith

theorem face_re (z : ℂ) : (z*z.sqrt).re = z.sqrt.re*(2*z.re-‖z‖) := by
  obtain ⟨h,k,j⟩ := sqrt_components z
  rw [mul_re]
  linear_combination z.sqrt.re * h + z.sqrt.im * k - z.sqrt.re * j

theorem face_im (z : ℂ) :
    (z*z.sqrt).im * (‖z‖+z.re) = z.im*z.sqrt.re*(‖z‖+2*z.re) := by
  obtain ⟨h,k,j⟩ := sqrt_components z
  rw [mul_im]
  have h₁ : ‖z‖+z.re=2*z.sqrt.re*z.sqrt.re := by linarith
  rw [←k]
  linear_combination z.sqrt.im * z.re * h₁

theorem face_size (z : ℂ) : normSq (z*z.sqrt) = ‖z‖^3 := by
  rw [normSq_mul,sqrt_normSq,normSq_eq_norm_sq]
  ring

theorem turn {z : ℂ} (h : 0 < z.re) (p : ℂ) :
    (p/(z*z.sqrt)).re * yield5 ‖z‖ =
      tilt z.re ‖z‖ * (p.re * (2*z.re-‖z‖)+
        z.im*p.im * ((‖z‖+2*z.re)/(‖z‖+z.re))) := by
  have hM := h.trans_le (re_le_norm z)
  have e : z.sqrt.re = tilt z.re ‖z‖ * √‖z‖ := by
    rw [sqrt_re,tilt,←Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hg : 0 < ‖z‖+z.re := by positivity
  have h₁ := face_im z
  have h₂ := (eq_div_iff hg.ne').mpr h₁
  rw [div_re,h₂,face_size,face_re,e,yield5]
  field_simp
  rw [Real.sq_sqrt hM.le]

theorem Target.deriv {t V : ℝ} {z p : ℂ}
    (hc : Target t z.re ‖z‖ p.re (z.im*p.im) V) (h : 0 < z.re) :
    (1-2*t)*fee V ≤ (p/(z*z.sqrt)).re := by
  have hM := h.trans_le (re_le_norm z)
  apply le_of_mul_le_mul_right _ (show 0 < yield5 ‖z‖ by unfold yield5; positivity)
  rw [turn h]
  exact hc
end Lag.Cert
