import Independent.Support

/-! Complete the arcs to the common successor whenever adding one
would not create a triangle. Only common predecessors are changed. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {K : Finset V} {z : V}

def Feeds (r : V → V → Prop) (K : Finset V) (u : V) :=
  ∀ x ∈ K, r u x

def Receives (r : V → V → Prop) (K : Finset V) (z : V) :=
  ∀ x ∈ K, r x z

def ExtendAt (r : V → V → Prop) (K : Finset V) (z a b : V) :=
  r a b ∨ (b = z ∧ Feeds r K a ∧ ¬ ∃ w, r z w ∧ r w a)

def Filled (r : V → V → Prop) (K : Finset V) (z : V) :=
  ∀ a, Feeds r K a → ¬ r a z → ∃ w, r z w ∧ r w a

omit [Fintype V] in
theorem Receives.outside (hz : Receives r K z) (hr : IsOriented r) : z ∉ K :=
  fun h => hr.loopless z (hz z h)

omit [Fintype V] in
theorem extend_graph (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hne : K.Nonempty) (hz : Receives r K z) :
    IsOriented (ExtendAt r K z) ∧ ¬ HasTriangle (ExtendAt r K z) ∧
      Filled (ExtendAt r K z) K z := by
  obtain ⟨x,hx⟩ := hne
  have hn : ¬ Feeds r K z := fun h => hr.asymmetric (h x hx) (hz x hx)
  have ho : IsOriented (ExtendAt r K z) := by
    apply IsOriented.of_asymmetric
    intro a b hab hba
    rcases hab with hab | ⟨rfl,ha,_⟩ <;> rcases hba with hba | ⟨rfl,hb,_⟩
    · exact hr.asymmetric hab hba
    · exact ht ⟨b,x,a,hb x hx,hz x hx,hab⟩
    · exact ht ⟨a,x,b,ha x hx,hz x hx,hba⟩
    · exact hn ha
  have bad {a b c : V} (h : ¬ ∃ w, r b w ∧ r w a) (hb : b = z)
      (hbc : ExtendAt r K z b c) (hca : ExtendAt r K z c a) (hab : ExtendAt r K z a b) :
      False := by
    have hc := different ho hbc
    have ha := different ho hab
    exact h ⟨c,hbc.resolve_right (fun h => hc (hb.trans h.1.symm)),
      hca.resolve_right (fun h => ha (h.1.trans hb.symm))⟩
  refine ⟨ho,?_,?_⟩
  · rintro ⟨a,b,c,hab,hbc,hca⟩
    have old {i j k : V} (hij : ExtendAt r K z i j) (hjk : ExtendAt r K z j k)
        (hki : ExtendAt r K z k i) : r i j := by
      rcases hij with h | ⟨rfl,h,hno⟩
      · exact h
      exact False.elim (bad hno rfl hjk hki (.inr ⟨rfl,h,hno⟩))
    exact ht ⟨a,b,c,old hab hbc hca,old hbc hca hab,old hca hab hbc⟩
  intro a ha hno
  have h' : Feeds r K a := fun u hu => (ha u hu).resolve_right
    (fun h => hz.outside hr (h.1 ▸ hu))
  by_contra h
  exact hno (.inr ⟨rfl,h',fun ⟨w,hw,ha⟩ => h ⟨w,.inl hw,.inl ha⟩⟩)

theorem extend_out (r : V → V → Prop) (K : Finset V) (z u : V) :
    (firstNeighbors r u).card ≤ (firstNeighbors (ExtendAt r K z) u).card :=
  card_le_card fun _ h => mem_firstNeighbors.mpr (.inl (mem_firstNeighbors.mp h))

theorem extend_in (r : V → V → Prop) (K : Finset V) (z u : V) :
    (incoming r u).card ≤ (incoming (ExtendAt r K z) u).card :=
  card_le_card fun _ h => mem_incoming.mpr (.inl (mem_incoming.mp h))

theorem extend_connected (hc : Irreducible r) (K : Finset V) (z : V) :
    Irreducible (ExtendAt r K z) :=
  fun H hne hcl => hc H hne fun _ _ h e => hcl h (.inl e)

end
end Triangle
