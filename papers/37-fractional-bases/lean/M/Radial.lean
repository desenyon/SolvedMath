module
public import M.Circular
public import M.Radius
public import M.LogMean
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Set

theorem radial_integral (f : ℝ → ℝ) :
    (∫ z : ℂ, f (‖z‖^2) ∂circular) = expMean f := by
  rw [circular_integral,←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  simp only [bell,Complex.norm_polarCoord_symm,sq_abs,smul_eq_mul]
  let b := fun t => f t * exp (-t)
  calc
    _ = (∫ t in Ioi (0:ℝ), (2*t) * b (t^2)) * ∫ _ in Ioo (-π) π, (2*π)⁻¹ := by
      rw [← setIntegral_prod_mul,Measure.volume_eq_prod]
      congr 1
      funext p
      dsimp [b]
      field_simp
    _ = expMean f := by
      have e := integral_comp_rpow_Ioi b (show (2:ℝ) ≠ 0 by norm_num)
      norm_num [smul_eq_mul,Real.rpow_two] at e
      rw [e,integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
        volume_real_Ioo_of_le (by linarith [pi_pos]),sub_neg_eq_add,← two_mul,smul_eq_mul,
        mul_inv_cancel₀ two_pi_pos.ne',mul_one]
      rfl

theorem circle_nonneg (f : ℂ → ℝ) (r : ℝ) (h : 0 ≤ circleAverage f 0 r) :
    0 ≤ ∫ t in Ioo (-π) π, f (Complex.polarCoord.symm (r,t)) := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t => f (circleMap 0 r t)),
    zero_add,show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
    smul_eq_mul] at h
  simp only [circleMap,zero_add,Complex.exp_ofReal_mul_I] at h
  simp only [Complex.polarCoord_symm_apply]
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr two_pi_pos)

theorem circular_nonneg (f : ℂ → ℝ) (h : ∀ r : ℝ, 0 < r → 0 ≤ circleAverage f 0 r) :
    0 ≤ ∫ z, f z ∂circular := by
  rw [circular_integral,←Complex.integral_comp_polarCoord_symm,polarCoord_target,
    Measure.volume_eq_prod]
  simp only [bell,Complex.norm_polarCoord_symm,sq_abs,smul_eq_mul]
  by_cases hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * (exp (-p.1^2)/π *
      f (Complex.polarCoord.symm p))) (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume)
  · rw [setIntegral_prod _ hi]
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    dsimp only
    rw [integral_const_mul,integral_const_mul]
    exact mul_nonneg (le_of_lt hr) (mul_nonneg (div_pos (exp_pos _) pi_pos).le
      (circle_nonneg f r (h r hr)))
  rw [integral_undef hi]

end Modulus
