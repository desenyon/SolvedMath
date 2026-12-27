module
public import Mathlib.Analysis.Complex.MeanValue

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Metric Set
open scoped ComplexConjugate

def Supported (F : ℂ → ℝ) : Prop :=
  Continuous F ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ∃ H : ℂ → ℂ,
    Differentiable ℂ H ∧ ‖H z‖ = F z ∧ ∀ w, dist w z ≤ δ → ‖H w‖ ≤ F w

theorem Supported.mul {F G : ℂ → ℝ} (h : Supported F) (k : Supported G) :
    Supported (fun z => F z * G z) := by
  obtain ⟨hc,r,hr,h⟩ := h
  obtain ⟨kc,s,hs,k⟩ := k
  refine ⟨hc.mul kc,min r s,lt_min hr hs,fun z => ?_⟩
  obtain ⟨H,hH,eH,bH⟩ := h z
  obtain ⟨K,hK,eK,bK⟩ := k z
  refine ⟨_,hH.mul hK,by simp [eH,eK],fun w hw => ?_⟩
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul (bH w (le_min_iff.mp hw).1) (bK w (le_min_iff.mp hw).2) (norm_nonneg _)
    ((norm_nonneg _).trans (bH w (le_min_iff.mp hw).1))

theorem circle_switch {F : ℂ → ℂ → ℝ}
    (h : Continuous (Function.uncurry F)) (x y : ℂ) (a b : ℝ) :
    circleAverage (fun z => circleAverage (F z) y b) x a =
      circleAverage (fun w => circleAverage (fun z => F z w) x a) y b := by
  simp only [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,
    integral_smul]
  congr 2
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact (h.comp (show Continuous (fun p : ℝ × ℝ =>
    (circleMap x a p.1, circleMap y b p.2)) by fun_prop)).continuousOn

theorem orbit (F : ℂ → ℝ) (z : ℂ) :
    circleAverage F 0 ‖z‖ = circleAverage (fun u => F (u*z)) 0 1 := by
  rw [circleAverage_eq_integral_add z.arg,circleAverage_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circleMap,zero_add,Complex.ofReal_one,one_mul,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  congr 1
  conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
  ring

theorem Supported.orbit_submean {F : ℂ → ℝ} (h : Supported F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ δ →
      circleAverage F 0 ‖z‖ ≤ circleAverage (fun w => circleAverage F 0 ‖w‖) z r := by
  obtain ⟨hc,δ,hδ,hs⟩ := h
  refine ⟨δ,hδ,fun z r hr hr' => ?_⟩
  simp only [orbit F]
  rw [circle_switch (F := fun w u => F (u*w)) (by unfold Function.uncurry; fun_prop)]
  apply circleAverage_mono
  · exact ContinuousOn.circleIntegrable' (by fun_prop)
  · apply ContinuousOn.circleIntegrable'
    apply Continuous.continuousOn
    simp only [circleAverage_def]
    refine (continuous_const (y := (2 * π)⁻¹)).smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun w θ => F (w * circleMap z r θ)) ?_ 0 (2*π))
    fun_prop
  intro u hu
  have eu : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  obtain ⟨H,hH,eH,bH⟩ := hs (u*z)
  have ha : Differentiable ℂ (fun w => H (u*w)) := hH.comp (by fun_prop)
  rw [← eH]
  calc ‖H (u*z)‖
    _ = ‖circleAverage (fun w => H (u*w)) z r‖ := by rw [ha.diffContOnCl.circleAverage]
    _ ≤ _ := norm_circleAverage_le_circleAverage_norm
    _ ≤ _ := by
      apply circleAverage_mono (ContinuousOn.circleIntegrable' ha.continuous.norm.continuousOn)
        (ContinuousOn.circleIntegrable' (by fun_prop))
      intro w hw
      apply bH
      rw [dist_eq_norm,← mul_sub,norm_mul,eu,one_mul,←dist_eq_norm,mem_sphere.mp hw,abs_of_pos hr]
      exact hr'

end Modulus
