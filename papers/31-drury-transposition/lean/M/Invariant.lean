module
public import M.Swap

@[expose] public section
noncomputable section
namespace Modulus
open Finset MeasureTheory Real

theorem preserve_bell {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : MeasurePreserving T μ μ) {f : X → ENNReal} (hm : Measurable f)
    (he : ∀ p, f (T p) = f p) :
    MeasurePreserving T (μ.withDensity f) (μ.withDensity f) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs]
  have e := setLIntegral_map (μ:=μ) hs hm h.measurable
  simp only [h.map_eq,he] at e
  exact e.symm

theorem preserve_involution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (T : X →ₗ[ℝ] X) (hi : Function.Involutive T) :
    MeasurePreserving T μ μ := by
  have ht : T.comp T = LinearMap.id := LinearMap.ext hi
  have e : (LinearMap.det T)^2 = 1 := by
    rw [sq,←LinearMap.det_comp,ht,LinearMap.det_id]
  have ha : |LinearMap.det T| = 1 := by nlinarith [sq_abs (LinearMap.det T),abs_nonneg (LinearMap.det T)]
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  have hn : LinearMap.det T ≠ 0 := by intro h; simp [h] at e
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hn,abs_inv,ha,inv_one,ENNReal.ofReal_one,one_smul]

variable {D : Type} [Fintype D] {v : D → ℂ}

theorem joint_density (p : (D → ℂ) × ℂ) :
    fog p.1 * bell p.2 =
      exp (-((∑ d, ‖p.1 d‖^2)+‖p.2‖^2))/((∏ _ : D, π)*π) := by
  rw [neg_add,exp_add,←sum_neg_distrib,exp_sum,←div_mul_div_comm]
  unfold fog bell
  rw [prod_div_distrib]

theorem shuttle_law (hv : normalized v) : MeasurePreserving (shuttle v)
    ((cloud D).prod circular) ((cloud D).prod circular) := by
  rw [cloud_density,circular,prod_withDensity fog_cont.measurable.ennreal_ofReal
    bell_cont.measurable.ennreal_ofReal]
  refine preserve_bell (preserve_involution _ (shuttleMap v) (shuttle_inv hv)) (by fun_prop) ?_
  intro p
  change ENNReal.ofReal (fog (shuttle v p).1) * ENNReal.ofReal (bell (shuttle v p).2) =
    ENNReal.ofReal (fog p.1) * ENNReal.ofReal (bell p.2)
  rw [←ENNReal.ofReal_mul (fog_pos _).le,←ENNReal.ofReal_mul (fog_pos _).le,joint_density,
    joint_density,shuttle_energy hv]

theorem shuttle_embedding (hv : normalized v) : MeasurableEmbedding (shuttle v) :=
  (shuttle_law hv).measurable.measurableEmbedding (shuttle_inv hv).injective

theorem shuttle_integral (hv : normalized v) (F : (D → ℂ) → ℝ) :
    (∫ p, F (shuttle v p).1 ∂(cloud D).prod circular) = ∫ z, F z ∂cloud D := by
  rw [(shuttle_law hv).integral_comp (shuttle_embedding hv) (fun p => F p.1)]
  simp [integral_fun_fst]

theorem marginal (hv : normalized v) (f : ℂ → ℝ) :
    (∫ z, f (observe v z) ∂cloud D) = ∫ t, f t ∂circular := by
  rw [←shuttle_integral hv (fun z => f (observe v z))]
  simp [observe_shuttle hv,integral_fun_snd]

theorem shuttle_int (hv : normalized v) {F : (D → ℂ) → ℝ} (hi : Integrable F (cloud D)) :
    Integrable (fun p => F (shuttle v p).1) ((cloud D).prod circular) :=
  ((shuttle_law hv).integrable_comp (hi.comp_fst circular).aestronglyMeasurable).mpr (hi.comp_fst _)

end Modulus
