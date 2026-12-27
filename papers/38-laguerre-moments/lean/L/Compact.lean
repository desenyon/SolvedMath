module
public import L.Represent

@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory Finset

theorem valid {f : ℕ → ℝ} (h : Admissible f) (hz : f 0 = 1) {r : ℝ}
    (hr : 0 < r) (hg : ∀ k, f k ≤ r^k) : Stieltjes f := by
  let R := r + 1
  obtain ⟨ν,rfl⟩ := represented R h hz hr (by unfold R; linarith) hg
  let T := fun t : Segment R => (t:ℝ)
  have hc : Continuous T := continuous_subtype_val
  refine ⟨ν.toMeasure.map T,?_,?_,fun k => ?_⟩
  · rw [isProbabilityMeasure_iff,Measure.map_apply hc.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]
  · rw [Measure.map_apply hc.measurable measurableSet_Ici.compl]
    have he : T ⁻¹' (Ici 0)ᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun t => ?_
      exact fun h => h t.property.1
    rw [he,measure_empty]
  have hm : Continuous (fun x : ℝ => x^k) := by fun_prop
  constructor
  · rw [integrable_map_measure hm.aestronglyMeasurable hc.aemeasurable,←integrableOn_univ]
    exact (hm.comp hc).continuousOn.integrableOn_compact isCompact_univ
  · rw [integral_map hc.aemeasurable hm.aestronglyMeasurable]
    rfl

theorem pate_stieltjes {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (h : Admissible (pate A)) : Stieltjes (pate A) := by
  let c := 1 + ∑ i, ∑ j, |A i j|
  have hc : 0 < c := by unfold c; positivity
  have e (i j) : |A i j| ≤ c := by
    have h₁ := single_le_sum (s:=univ) (f:=fun k => |A i k|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    have h₂ := single_le_sum (s:=univ) (f:=fun l => ∑ k, |A l k|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    unfold c
    linarith
  exact valid h (pate_zero A) (by positivity) (pate_growth A hc e)
end Lag
