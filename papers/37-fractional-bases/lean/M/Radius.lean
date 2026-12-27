module
public import M.Orbit

@[expose] public section
noncomputable section
namespace Modulus
open Real Metric Set
open scoped ComplexConjugate

theorem mean_norm_square (z : ℂ) (r : ℝ) :
    circleAverage (fun w => ‖w‖^2) z r = ‖z‖^2 + r^2 := by
  let H := fun w : ℂ => 2 * (w * conj z) + ((r^2 - ‖z‖^2 : ℝ) : ℂ)
  have hh : Differentiable ℂ H := by unfold H; fun_prop
  have e : circleAverage (fun w => ‖w‖^2) z r =
      circleAverage (Complex.reCLM ∘ H) z r := by
    apply circleAverage_congr_sphere
    intro w hw
    have h : ‖w-z‖^2 = r^2 := by
      rw [←dist_eq_norm,mem_sphere.mp hw,sq_abs]
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm] at h
    simp only [Function.comp_apply,Complex.reCLM_apply,H,Complex.add_re,Complex.ofReal_re,
      two_mul,Complex.add_re]
    linarith
  rw [e,Complex.reCLM.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable' hh.continuous.continuousOn),hh.diffContOnCl.circleAverage]
  simp [H,two_mul,Complex.mul_conj,Complex.sq_norm,-Complex.ofReal_pow]

theorem Supported.monotone {F : ℂ → ℝ} (h : Supported F) :
    MonotoneOn (circleAverage F 0) (Ici 0) := by
  obtain ⟨δ,hδ,hm⟩ := h.orbit_submean
  let U := fun z : ℂ => circleAverage F 0 ‖z‖
  have hc : Continuous U := (Real.Continuous.circleAverage h.1).comp continuous_norm
  intro s hs t _ hst
  have hs0 : 0 ≤ s := hs
  have ht := hs0.trans hst
  by_contra! hb
  obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt (sub_pos.mpr hb) (t^2)
  let V := fun z : ℂ => U z + ε • ‖z‖^2
  have hv : Continuous V := by unfold V; fun_prop
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0:ℂ) t).exists_isMaxOn
    ⟨0,mem_closedBall_self ht⟩ hv.continuousOn
  have hz' : ‖z‖ < t := by
    refine lt_of_le_of_ne (by simpa using mem_closedBall.mp hz) ?_
    intro eq
    have hl := hmax (show (s : ℂ) ∈ closedBall (0:ℂ) t by simpa [abs_of_nonneg hs0])
    change V s ≤ V z at hl
    simp only [V,U,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0,smul_eq_mul] at hl
    nlinarith [mul_nonneg hε.le (sq_nonneg s)]
  let r := min δ (t-‖z‖)
  have hr : 0 < r := lt_min hδ (sub_pos.mpr hz')
  have hi : circleAverage V z r ≤ V z := by
    apply circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable' hv.continuousOn)
    intro w hw
    apply hmax
    rw [mem_closedBall,dist_zero_right]
    have hwr : ‖w-z‖ = r := by rw [←dist_eq_norm,mem_sphere.mp hw,abs_of_pos hr]
    linarith [norm_sub_norm_le w z, show r ≤ t-‖z‖ from min_le_right _ _]
  unfold V at hi
  rw [circleAverage_fun_add (ContinuousOn.circleIntegrable' hc.continuousOn)
    (ContinuousOn.circleIntegrable' (by fun_prop)),circleAverage_fun_smul,
    mean_norm_square,smul_eq_mul,smul_eq_mul] at hi
  have hm' : U z ≤ circleAverage U z r := hm z r hr (min_le_left _ _)
  nlinarith [mul_pos hε (sq_pos_of_pos hr)]

end Modulus
