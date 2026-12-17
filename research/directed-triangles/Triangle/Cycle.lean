import Triangle.Boundary
/-! The four possible tight witnesses must form a chordless directed cycle. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

structure Cycle (r : V → V → Prop) (a b c e : V) : Prop where
  ab : r a b
  bc : r b c
  ce : r c e
  ea : r e a

def Low (r : V → V → Prop) (d : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => (incoming r v).card < d

@[simp] theorem mem_low {x : V} : x ∈ Low r d ↔ (incoming r x).card < d := by
  classical
  simp [Low]

omit [Fintype V] in
theorem different (hr : IsOriented r) {x y : V} (h : r x y) : x ≠ y :=
  fun e => hr.loopless y (e ▸ h)

omit [Fintype V] in
theorem apart (hr : IsOriented r) {x y z : V} (h : r x y) (k : r y z) : x ≠ z :=
  fun e => hr.asymmetric (show r z y from e ▸ h) k

omit [Fintype V] in
theorem four_or_more [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    {S : Finset V} (hp : ∀ x, ∃ y ∈ S, r y x) (hs : S.card ≤ 4) :
    ∃ a b c e, Cycle r a b c e ∧ ∀ v, v ∈ S ↔ v = a ∨ v = b ∨ v = c ∨ v = e := by
  classical
  obtain ⟨e, he, _⟩ := hp (Classical.arbitrary V)
  obtain ⟨c, hc, hce⟩ := hp e
  obtain ⟨b, hb, hbc⟩ := hp c
  obtain ⟨a, ha, hab⟩ := hp b
  have hae : a ≠ e := by
    rintro rfl
    exact ht ⟨a, b, c, hab, hbc, hce⟩
  have heq : ({a, b, c, e} : Finset V) = S := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))
    simpa [different hr hab, different hr hbc, different hr hce, apart hr hab hbc,
      apart hr hbc hce, hae] using hs
  have hall (v : V) : v ∈ S ↔ v = a ∨ v = b ∨ v = c ∨ v = e := by rw [← heq]; simp
  refine ⟨a,b,c,e,⟨hab,hbc,hce,?_⟩,hall⟩
  obtain ⟨u, hu, hua⟩ := hp a
  rcases (hall u).mp hu with rfl | rfl | rfl | rfl
  · exact absurd hua (hr.loopless _)
  · exact absurd hua (hr.asymmetric hab)
  · exact False.elim (ht ⟨a,b,u,hab,hbc,hua⟩)
  · exact hua

variable {a b c e : V}

omit [Fintype V] in
theorem Cycle.rotate (h : Cycle r a b c e) : Cycle r b c e a :=
  ⟨h.bc,h.ce,h.ea,h.ab⟩

theorem Cycle.diagonal (h : Cycle r a b c e) (hr : IsOriented r) (ht : ¬ HasTriangle r) :
    c ∈ neutral r a := mem_neutral.mpr
  ⟨(apart hr h.ab h.bc).symm, fun f => ht ⟨a,c,e,f,h.ce,h.ea⟩,
    fun f => ht ⟨a,b,c,h.ab,h.bc,f⟩⟩

theorem two_steps (hr : IsOriented r) (ht : ¬HasTriangle r) {x y z : V}
    (h : r x y) (k : r y z) : r x z ∨ z ∈ neutral r x := by
  by_cases hf : r x z
  · exact .inl hf
  exact .inr (mem_neutral.mpr ⟨(apart hr h k).symm, hf, fun g => ht ⟨x,y,z,h,k,g⟩⟩)

end
end Triangle
