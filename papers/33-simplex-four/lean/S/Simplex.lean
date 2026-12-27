module
public import S.Unique
@[expose] public section
noncomputable section
namespace Four
open Matrix Set MeasureTheory
open scoped Kronecker

theorem transpose_factors (k : ℕ) :
    (ones k ⊗ₖ simplex).permanent = (simplex ⊗ₖ ones k).permanent := by
  let e := Equiv.prodComm (Fin k) (Fin 4)
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply,ones,kroneckerMap_apply,e]

def pate (k : ℕ) := (ones k ⊗ₖ simplex).permanent / (k.factorial : ℝ)^4

theorem pate_vals (k : ℕ) : pate k = ((4/3:ℝ)^4)^k * vals k := by
  rw [pate,transpose_factors]
  exact formula k

theorem simplex_four :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 ((4/3:ℝ)^4))ᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧
        (ones k ⊗ₖ simplex).permanent / (k.factorial : ℝ)^4 = ∫ x, x^k ∂μ := by
  obtain ⟨ν,hν⟩ := moment_rep
  let T := fun t : UnitSeg => (4/3:ℝ)^4 * t
  have hc : Continuous T := by unfold T;fun_prop
  refine ⟨ν.toMeasure.map T,?_,?_,fun k => ?_⟩
  · rw [isProbabilityMeasure_iff,Measure.map_apply hc.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]
  · rw [Measure.map_apply hc.measurable measurableSet_Icc.compl]
    have he : T ⁻¹' (Icc 0 ((4/3:ℝ)^4))ᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun t => ?_
      exact fun h => h ⟨mul_nonneg (by norm_num) t.property.1,
        mul_le_of_le_one_right (by norm_num) t.property.2⟩
    rw [he,measure_empty]
  have hm : Continuous (fun x : ℝ => x^k) := by fun_prop
  constructor
  · rw [integrable_map_measure hm.aestronglyMeasurable hc.aemeasurable,←integrableOn_univ]
    exact (hm.comp hc).continuousOn.integrableOn_compact isCompact_univ
  · rw [integral_map hc.aemeasurable hm.aestronglyMeasurable]
    change pate k = _
    simp only [pate_vals,hν,moment,T,mul_pow,integral_const_mul]
end Four
