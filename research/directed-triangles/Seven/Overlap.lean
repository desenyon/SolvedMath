import Tiers

/-! Two consequences of filling the neighborhood of a critical vertex.
Shared successors force intersecting closed predecessor sets.
Two consecutive arcs cannot both have disjoint sets of successors
at their endpoints. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {x y z : V}

open scoped Classical in
def closedIn (r : V → V → Prop) (x : V) := insert x (incoming r x)

@[simp] theorem mem_closedIn : z ∈ closedIn r x ↔ z = x ∨ r z x := by
  classical
  simp [closedIn]

theorem closedIn_size (hr : IsOriented r) (x : V) :
    (closedIn r x).card = (incoming r x).card + 1 := by
  classical
  unfold closedIn
  exact card_insert_of_notMem (by simp [hr.loopless x])

theorem zero_col (hr : IsOriented r) : entry r x z = 0 ↔ z ∈ closedIn r x := by
  rw [mem_closedIn]
  constructor
  · intro h
    by_cases he : z = x
    · exact .inl he
    exact .inr (entry_zero (Ne.symm he) h)
  rintro (rfl|h)
  · exact entry_diag hr _
  exact entry_rev hr h

theorem avoid (hr : IsOriented r) (ht : ¬HasTriangle r) (e : r x y) :
    Disjoint (firstNeighbors r y) (closedIn r x) := by
  apply disjoint_left.mpr
  intro v hv he
  have hv' := mem_firstNeighbors.mp hv
  rcases mem_closedIn.mp he with h|h
  · exact (apart hr e hv') h.symm
  exact ht ⟨x,y,v,e,hv',h⟩

theorem common_closed (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : d ≤ (firstNeighbors r z).card)
    (hx : d ≤ (incoming r x).card + 1) (hy : d ≤ (incoming r y).card + 1)
    (ex : r x z) (ey : r y z) :
    ∃ w, w ∈ closedIn r x ∧ w ∈ closedIn r y := by
  classical
  by_contra! h
  have hd : Disjoint (closedIn r x) (closedIn r y) :=
    disjoint_left.mpr (fun w hw => h w hw)
  have he : Disjoint (firstNeighbors r z) (closedIn r x ∪ closedIn r y) :=
    disjoint_union_right.mpr ⟨avoid hr ht ex,avoid hr ht ey⟩
  have hmiss : z ∉ firstNeighbors r z ∪ (closedIn r x ∪ closedIn r y) := by
    simp [hr.loopless z,(different hr ex).symm,(different hr ey).symm,
      hr.asymmetric ex,hr.asymmetric ey]
  have hcard := card_le_univ (insert z (firstNeighbors r z ∪ (closedIn r x ∪ closedIn r y)))
  rw [card_insert_of_notMem hmiss,card_union_of_disjoint he,
    card_union_of_disjoint hd,closedIn_size hr,closedIn_size hr] at hcard
  omega

/-- If the two out-neighborhoods fill the complement of the tail's
closed predecessors, no third vertex can send to both endpoints. -/
theorem closed_only (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (hi : ∀ v, d ≤ (incoming r v).card + 1)
    (hx : d ≤ (firstNeighbors r x).card) (hy : d ≤ (firstNeighbors r y).card)
    (hxy : r x y) (hd : Disjoint (firstNeighbors r x) (firstNeighbors r y))
    {p : V} (hp : p ∈ closedIn r x) (hp' : p ∈ closedIn r y) : p = x := by
  classical
  by_contra hne
  have hpx := (mem_closedIn.mp hp).resolve_left hne
  have hpy := (mem_closedIn.mp hp').resolve_left (fun e => hr.asymmetric hxy (e ▸ hpx))
  have he : Disjoint (firstNeighbors r x ∪ firstNeighbors r y) (closedIn r p) :=
    disjoint_union_left.mpr ⟨avoid hr ht hpx,avoid hr ht hpy⟩
  have hmiss : x ∉ (firstNeighbors r x ∪ firstNeighbors r y) ∪ closedIn r p := by
    simp [hr.loopless x,hr.asymmetric hxy,Ne.symm hne,hr.asymmetric hpx]
  have hcard := card_le_univ (insert x ((firstNeighbors r x ∪ firstNeighbors r y) ∪ closedIn r p))
  rw [card_insert_of_notMem hmiss,card_union_of_disjoint he,card_union_of_disjoint hd,
    closedIn_size hr] at hcard
  have := hi p
  omega

theorem no_chain (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ v, d ≤ (incoming r v).card + 1)
    (hxy : r x y) (hyz : r y z)
    (hd : Disjoint (firstNeighbors r x) (firstNeighbors r y))
    (hd' : Disjoint (firstNeighbors r y) (firstNeighbors r z)) : False := by
  classical
  have hxz : Disjoint (firstNeighbors r x) (firstNeighbors r z) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨w,hw,hw'⟩ := common_closed hr ht hn (ho v) (hi x) (hi z)
      (mem_firstNeighbors.mp hv) (mem_firstNeighbors.mp hv')
    have hwy : w ∈ closedIn r y := by
      have hsub' : firstNeighbors r z ⊆ neutral r y := by
        intro u hu
        exact (two_steps hr ht hyz (mem_firstNeighbors.mp hu)).resolve_left
          (fun e => disjoint_left.mp hd' (mem_firstNeighbors.mpr e) hu)
      have he' := eq_of_subset_of_card_le hsub' (by
        have := partition hr y
        have := hi y
        have := ho y
        have := ho z
        omega)
      by_contra h
      have hnot : ¬r y w := fun e => disjoint_left.mp (avoid hr ht hxy)
        (mem_firstNeighbors.mpr e) hw
      have hne : w ≠ y ∧ ¬r w y := not_or.mp (mt mem_closedIn.mpr h)
      have hwz := mem_firstNeighbors.mp (show w ∈ firstNeighbors r z from
        he'.symm ▸ mem_neutral.mpr ⟨hne.1,hnot,hne.2⟩)
      rcases mem_closedIn.mp hw' with heq|e
      · exact different hr hwz heq.symm
      exact hr.asymmetric hwz e
    have wx := closed_only hr ht hn hi (ho x) (ho y) hxy hd hw hwy
    have wy := closed_only hr ht hn hi (ho y) (ho z) hyz hd' hwy hw'
    exact different hr hxy (wx.symm.trans wy)
  have hdis : Disjoint (firstNeighbors r x ∪ firstNeighbors r y) (firstNeighbors r z) :=
    disjoint_union_left.mpr ⟨hxz,hd'⟩
  have hmiss : x ∉ (firstNeighbors r x ∪ firstNeighbors r y) ∪ firstNeighbors r z := by
    have hzx : ¬ r z x := fun e => ht ⟨x,y,z,hxy,hyz,e⟩
    simp [hr.loopless x,hr.asymmetric hxy,hzx]
  have hcard := card_le_univ (insert x ((firstNeighbors r x ∪ firstNeighbors r y) ∪ firstNeighbors r z))
  rw [card_insert_of_notMem hmiss,card_union_of_disjoint hdis,card_union_of_disjoint hd] at hcard
  have := ho x
  have := ho y
  have := ho z
  omega

end
end Triangle
