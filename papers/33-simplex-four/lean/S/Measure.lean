module
public import S.Hull
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section
namespace Four
open Set MeasureTheory Finset

def transform (μ : ProbabilityMeasure UnitSeg) (u : U) :=
  ∫ t, K t u ∂μ.toMeasure

theorem transform_closed : IsClosed (range transform) := by
  apply IsCompact.isClosed
  apply isCompact_range
  apply continuous_pi
  intro u
  have hc : Continuous (fun t : UnitSeg => K t u) :=
    Continuous.inv₀ (by fun_prop) (fun t => (small_pos t.property u.property).ne')
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(UnitSeg,ℝ))

theorem finite_transform {ι : Type} [Fintype ι] (p : ι → ℝ) (t : ι → UnitSeg)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, p i • K (t i)) ∈ range transform := by
  let m := fun i => ENNReal.ofReal (p i) • Measure.dirac (t i)
  have ht : IsProbabilityMeasure (∑ i, m i) := by
    rw [isProbabilityMeasure_iff,Measure.finsetSum_apply]
    simp only [m,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]
  refine ⟨⟨_,ht⟩,?_⟩
  funext u
  change (∫ t, K t u ∂∑ i, m i) = _
  have hi (i : ι) : Integrable (fun t => K t u) (m i) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _ => hi i),Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold m
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i)]
  rfl

theorem represents {g : U → ℝ} (hg : g ∈ hull K) : g ∈ range transform := by
  refine closure_minimal ?_ transform_closed hg
  intro f hf
  obtain ⟨ι,inst,p,z,hp,hs,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hf
  choose t ht using hz
  simp_rw [←ht]
  exact finite_transform p t hp hs
end Four
