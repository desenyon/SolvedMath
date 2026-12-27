module
public import L.Test
public import L.Growth
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory Finset
def Stieltjes (f : ℕ → ℝ) :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Ici 0)ᶜ = 0 ∧
    ∀ k : ℕ, Integrable (fun t => t^k) μ ∧ f k = ∫ t, t^k ∂μ

theorem approx {f : ℕ → ℝ} (h : Admissible f) (hz : f 0 = 1) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hg : ∀ k, f k ≤ r^k) :
    f ∈ closure (convexHull ℝ (Set.range (fun t : Icc 0 R => atom t))) := by
  by_contra he
  obtain ⟨L,a,hl,hm⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _).closure isClosed_closure he
  have ht : 0 ≤ (L - a • (ContinuousLinearMap.proj 0 : (ℕ → ℝ) →L[ℝ] ℝ)) f := by
    refine h.restrict hr hR hg _ ?_
    intro t ht
    have e := hm (atom t) (subset_closure (subset_convexHull ℝ _
      (show atom t ∈ Set.range (fun x : Icc 0 R => atom x) from ⟨⟨t,ht⟩,rfl⟩)))
    change 0 ≤ L (atom t) - a * t^0
    simpa using sub_nonneg.mpr e.le
  change 0 ≤ L f - a * f 0 at ht
  rw [hz,mul_one] at ht
  exact hl.not_ge (sub_nonneg.mp ht)

variable (R : ℝ)
abbrev Segment (R : ℝ) := Icc 0 R

def segmentMoments (μ : ProbabilityMeasure (Segment R)) (k : ℕ) :=
  ∫ t, (t:ℝ)^k ∂μ.toMeasure

theorem transform_closed : IsClosed (Set.range (segmentMoments R)) := by
  apply IsCompact.isClosed
  apply isCompact_range
  apply continuous_pi
  intro k
  have hc : Continuous (fun t : Segment R => (t:ℝ)^k) := by fun_prop
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(Segment R,ℝ))
theorem finite_transform {ι : Type} [Fintype ι] (p : ι → ℝ) (t : ι → Segment R)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, p i • atom (t i)) ∈ Set.range (segmentMoments R) := by
  let m := fun i => ENNReal.ofReal (p i) • Measure.dirac (t i)
  have ht : IsProbabilityMeasure (∑ i, m i) := by
    rw [isProbabilityMeasure_iff,Measure.finsetSum_apply]
    simp only [m,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]
  refine ⟨⟨_,ht⟩,?_⟩
  funext u
  change (∫ t : Segment R, (t:ℝ)^u ∂∑ i, m i) = _
  have hi (i : ι) : Integrable (fun t : Segment R => (t:ℝ)^u) (m i) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _ => hi i),Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold m
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i)]
  rfl

theorem represented {f : ℕ → ℝ} (h : Admissible f) (hz : f 0 = 1) {r : ℝ}
    (hr : 0 < r) (hR : r < R) (hg : ∀ k, f k ≤ r^k) :
    f ∈ Set.range (segmentMoments R) := by
  refine closure_minimal ?_ (transform_closed R) (approx h hz hr hR hg)
  intro g he
  obtain ⟨ι,inst,p,z,hp,hs,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp he
  choose t ht using hz
  simp_rw [←ht]
  exact finite_transform R p t hp hs
end Lag
