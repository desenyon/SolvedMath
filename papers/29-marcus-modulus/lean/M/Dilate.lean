module
public import M.Transport
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section
namespace Modulus
open Finset Real MeasureTheory

variable {D : Type} [Fintype D]

def dilate (l : D → ℝ) : (D → ℂ) →ₗ[ℝ] (D → ℂ) :=
  LinearMap.pi (fun d => (√(1+l d) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).comp (LinearMap.proj d))

def logRatio (l : D → ℝ) (z : D → ℂ) := ∑ d, (log (1+l d) - l d * ‖z d‖^2)

variable {l : D → ℝ}

omit [Fintype D] in
theorem dilate_apply (l : D → ℝ) (z : D → ℂ) (d : D) :
    dilate l z d = √(1+l d) • z d := rfl

theorem dilate_det (hl : ∀ d, 0 ≤ l d) :
    LinearMap.det (dilate l) = ∏ d, (1+l d) := by
  rw [dilate,LinearMap.det_pi (fun d => √(1+l d) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))]
  apply prod_congr rfl
  intro d _
  rw [LinearMap.det_smul,Complex.finrank_real_complex,LinearMap.det_id,mul_one,
    sq_sqrt (by linarith [hl d])]

theorem dilate_change (hl : ∀ d, 0 ≤ l d) (F : (D → ℂ) → ℝ) :
    (∫ z, F z) = (∏ d, (1+l d)) * ∫ z, F (dilate l z) := by
  have h : MeasurableEmbedding (dilate l) := by
    apply (dilate l).continuous_of_finiteDimensional.measurable.measurableEmbedding
    intro z w e
    funext d
    have hh := congrFun e d
    rw [dilate_apply,dilate_apply,Complex.real_smul,Complex.real_smul] at hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (sqrt_pos_of_pos (by linarith [hl d] : 0 < 1+l d)).ne') hh
  have hp : 0 < ∏ d, (1+l d) := prod_pos fun d _ => by linarith [hl d]
  rw [← h.integral_map,Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    ((dilate_det hl).trans_ne hp.ne'),dilate_det hl,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr hp),smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem dilate_ratio (hl : ∀ d, 0 ≤ l d) (z : D → ℂ) :
    (∏ d, (1+l d)) * fog (dilate l z) = fog z * exp (logRatio l z) := by
  rw [logRatio,exp_sum,fog,fog,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro d _
  have h : 0 < 1 + l d := by linarith [hl d]
  rw [bell,bell,dilate_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt h.le,exp_sub,exp_log h]
  rw [show -((1+l d) * ‖z d‖^2) = -‖z d‖^2 - l d * ‖z d‖^2 by ring,exp_sub]
  ring

theorem cloud_integral (F : (D → ℂ) → ℝ) :
    (∫ z, F z ∂cloud D) = ∫ z, fog z * F z := by
  rw [cloud_density,density_integral fog_cont.measurable (fun z => (fog_pos z).le)]
  rfl

theorem tilt_change (hl : ∀ d, 0 ≤ l d) (F : (D → ℂ) → ℝ) :
    (∫ z, F z ∂cloud D) = ∫ z, exp (logRatio l z) * F (dilate l z) ∂cloud D := by
  rw [cloud_integral,cloud_integral,dilate_change hl,←integral_const_mul]
  congr 1
  funext z
  rw [←mul_assoc,dilate_ratio hl,mul_assoc]

end Modulus
