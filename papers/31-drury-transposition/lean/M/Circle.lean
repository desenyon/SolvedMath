module
public import Mathlib.Analysis.Complex.MeanValue
public import M.Circular

@[expose] public section
noncomputable section
namespace Transposition
open Real MeasureTheory

theorem circle_square {F : ℂ → ℂ} (h : Differentiable ℂ F) (r : ℝ) :
    ‖F 0‖^2 ≤ circleAverage (fun w => ‖F w‖^2) 0 r := by
  have hc := h.continuous
  have a : ‖F 0‖ ≤ circleAverage (fun w => ‖F w‖) 0 r := by
    have ha := norm_circleAverage_le_circleAverage_norm (f:=F) (c:=0) (R:=r)
    rwa [DiffContOnCl.circleAverage h.diffContOnCl] at ha
  have b : circleAverage (fun w => (2*‖F 0‖) • ‖F w‖) 0 r ≤
      circleAverage (fun w => ‖F w‖^2 + ‖F 0‖^2) 0 r := by
    apply circleAverage_mono
    · apply ContinuousOn.circleIntegrable'; fun_prop
    · apply ContinuousOn.circleIntegrable'; fun_prop
    intro w _
    rw [smul_eq_mul]; nlinarith [sq_nonneg (‖F w‖-‖F 0‖)]
  rw [circleAverage_fun_smul,smul_eq_mul,circleAverage_fun_add
    (f₁:=fun w => ‖F w‖^2) (f₂:=fun _ => ‖F 0‖^2)
    (by apply ContinuousOn.circleIntegrable'; fun_prop) continuousOn_const.circleIntegrable',
    circleAverage_const] at b
  nlinarith only [b,mul_le_mul_of_nonneg_left a (norm_nonneg (F 0))]

def orbit (F : ℂ → ℝ) (r : ℝ) (z : ℂ) := circleAverage (fun w => F (z+w)) 0 r

theorem orbit_law {F : ℂ → ℝ} (h : Continuous F) (hi : Integrable F) (r : ℝ) :
    Integrable (orbit F r) ∧ (∫ z, orbit F r z) = ∫ z, F z := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 (2*π))
  let G := fun (z : ℂ) (t : ℝ) => F (z+circleMap 0 r t)
  have hc : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hint : Integrable (Function.uncurry G) (volume.prod ν) := by
    rw [integrable_prod_iff' hc.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall fun t =>
        ((measurePreserving_add_right volume (circleMap 0 r t)).integrable_comp hi.aestronglyMeasurable).mpr hi
    · simp only [G,Function.uncurry,integral_add_right_eq_self (fun z => ‖F z‖)]
      exact integrable_const _
  have e : orbit F r = fun z => (2*π)⁻¹ * ∫ t, G z t ∂ν := by
    funext z
    rw [orbit,circleAverage_def,intervalIntegral.integral_of_le (by positivity)]
    rfl
  rw [e]
  refine ⟨hint.integral_prod_left.const_mul _,?_⟩
  rw [integral_const_mul,integral_integral_swap hint]
  simp only [G,integral_add_right_eq_self F,integral_const,ν,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),smul_eq_mul]
  field_simp

end Transposition
