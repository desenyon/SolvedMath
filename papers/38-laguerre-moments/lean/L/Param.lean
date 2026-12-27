module
public import L.Lens
@[expose] public section
noncomputable section
namespace Lag
open Set Filter Topology MeasureTheory

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem param_ct {s : Set X} {a b : ℝ} {F : X → ℝ → E} (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry F) (s ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..b, F x t) s := by
  let g := fun t => max a (min b t)
  let H := fun (x : s) t => F x.1 (g t)
  have hh : Continuous (Function.uncurry H) := by
    let f := fun x : s × ℝ => (x.1.val,g x.2)
    have h : Continuous f := by unfold f g;fun_prop
    exact hc.comp_continuous h fun x => ⟨x.1.property,le_max_left _ _,
      max_le hab (min_le_left _ _)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hh a b).congr ?_
  intro x
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  simp only [H,g,min_eq_right ht.2,max_eq_right ht.1]

omit [NormedSpace ℝ E] in
theorem param_fix {s : Set X} {a b : ℝ} {F : X → ℝ → E}
    (hc : ContinuousOn (Function.uncurry F) (s ×ˢ Icc a b)) {x : X} (hx : x ∈ s) :
    ContinuousOn (F x) (Icc a b) :=
  hc.comp (f:=fun t => (x,t)) (by fun_prop) (fun _ ht => ⟨hx,ht⟩)

theorem narrow {Y : Type*} [TopologicalSpace Y] {s : Set (X × Y)}
    (hs : IsOpen s) {x : X} {K : Set Y} (hk : IsCompact K)
    (h : ∀ t ∈ K, (x,t) ∈ s) : ∃ u ∈ 𝓝 x, u ×ˢ K ⊆ s := by
  obtain ⟨u,v,hu,_,hx,hv,he⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) hk hs
    (by rintro ⟨a,t⟩ ⟨ha,ht⟩;obtain rfl : a=x := ha;exact h t ht)
  exact ⟨u,hu.mem_nhds (hx (mem_singleton x)),fun _ hz => he ⟨hz.1,hv hz.2⟩⟩

theorem param_deriv {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {F G : 𝕜 → ℝ → E} {s : Set 𝕜} {x : 𝕜} {a b : ℝ} (hab : a ≤ b) (hs : s ∈ 𝓝 x)
    (hf : ContinuousOn (Function.uncurry F) (s ×ˢ Icc a b))
    (hg : ContinuousOn (Function.uncurry G) (s ×ˢ Icc a b))
    (hd : ∀ p ∈ s, ∀ t ∈ Ioo a b, HasDerivAt (fun u => F u t) (G p t) p) :
    HasDerivAt (fun u => ∫ t in a..b, F u t) (∫ t in a..b, G x t) x := by
  obtain ⟨k,hk,hx,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
  have hm := hsub.trans interior_subset
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (fun _ hh => ⟨hm hh.1,hh.2⟩))
  have hf' (p) (hp : p ∈ s) : IntervalIntegrable (F p) volume a b :=
    (show ContinuousOn (F p) (uIcc a b) by rw [uIcc_of_le hab];exact param_fix hf hp).intervalIntegrable
  have hg' : IntervalIntegrable (G x) volume a b :=
    (show ContinuousOn (G x) (uIcc a b) by rw [uIcc_of_le hab];exact param_fix hg (mem_of_mem_nhds hs)).intervalIntegrable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun _ => C) (mem_interior_iff_mem_nhds.mp hx)
    ?_ (hf' x (mem_of_mem_nhds hs)) (by rw [uIoc_of_le hab]; exact hg'.aestronglyMeasurable) ?_
    (continuous_const.intervalIntegrable a b) ?_).2
  · filter_upwards [hs] with p hp;rw [uIoc_of_le hab];exact (hf' p hp).aestronglyMeasurable
  · rw [uIoc_of_le hab]
    exact Eventually.of_forall fun t ht p hp => hC (p,t) ⟨hp,Ioc_subset_Icc_self ht⟩
  rw [uIoc_of_le hab]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ b from by rw [ae_iff]; simp] with t ht
  intro h p hp
  exact hd p (hm hp) t ⟨h.1,lt_of_le_of_ne h.2 ht⟩
end Lag
