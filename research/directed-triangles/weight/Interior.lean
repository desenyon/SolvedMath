import Expansion

/-! Restrict a simultaneous expansion inequality to a smallest support.
When every vertex has an outgoing arc, the support has no internal sink. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V} {q : V → ℤ}

omit [Fintype V] in
theorem Expansion.delete_sink [DecidableEq V] (h : Expansion r T q) (x : V)
    (hn : ∀ u ∈ T, ¬r x u) : Expansion r (T.erase x) q := by
  refine ⟨fun _ hu => h.pos _ (mem_erase.mp hu).2,?_⟩
  intro z D hs hz
  have hk := hs.trans (erase_subset x T)
  have eq : entering r (T.erase x) D = entering r T D := by
    ext u
    rw [mem_entering,mem_entering,mem_erase]
    constructor
    · exact fun e => ⟨e.1.2,e.2⟩
    intro e
    refine ⟨⟨?_,e.1⟩,e.2⟩
    rintro rfl
    obtain ⟨v,hv,ev⟩ := e.2.2
    exact hn v (hk hv) ev
  rw [eq]
  exact h.bound z D hk hz

theorem internal_expansion [Nonempty V] (hr : IsOriented r)
    (ho : ∀ u, ∃ v, r u v) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ u ∈ T, ∃ v ∈ T, r u v) ∧ ∃ q, Expansion r T q := by
  classical
  obtain ⟨U,hu,q,hq⟩ := simultaneous_expansion hr
  let C := U.powerset.filter fun S => S.Nonempty ∧ Expansion r S q
  obtain ⟨T,hm,hmin⟩ := exists_min_image C Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hu,hq⟩⟩
  obtain ⟨hs,ht,h⟩ := mem_filter.mp hm
  refine ⟨T,ht,?_,q,h⟩
  intro x hx
  by_contra! hn
  have e : (T.erase x).Nonempty := by
    by_contra he
    have empty : entering r T {x} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv,hv',_⟩ := mem_entering.mp hv
      exact he ⟨v,mem_erase.mpr ⟨fun eq => hv' (mem_singleton.mpr eq),hv⟩⟩
    obtain ⟨z,hz⟩ := ho x
    have k := h.bound z {x} (singleton_subset_iff.mpr hx) (by simpa using hz)
    rw [empty,sum_empty,sum_singleton] at k
    exact (h.pos x hx).not_ge k
  have k := hmin (T.erase x) (mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp hs)),e,h.delete_sink x hn⟩)
  exact (card_erase_lt_of_mem hx).not_ge k

end
end Triangle
