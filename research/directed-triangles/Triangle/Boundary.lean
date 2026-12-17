import Triangle.Cover

/-! Restrictions on a counterexample at the one-third threshold. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

/-- A small internal outdegree, obtained by setting every outside weight to zero. -/
theorem internal [DecidableEq V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    {X : Finset V} (hX : X.Nonempty) :
    ∃ v ∈ X, 2 * (firstNeighbors r v ∩ X).card + 1 ≤ X.card := by
  classical
  obtain ⟨x, hx⟩ := hX
  let w : V → ℕ := fun y => 0 + if y ∈ X then 1 else 0
  obtain ⟨v, hv, hw⟩ := weighted hr ht w ⟨x, by simp [w, hx]⟩
  have hvm : v ∈ X := by by_contra hn; simp [w, hn] at hv
  unfold w at hw
  rw [sum_bonus, sum_bonus] at hw
  simp only [sum_const_zero, zero_add, mul_one] at hw
  let S := firstNeighbors r v ∩ X ∪ (neutral r v ∩ X)
  have hs : insert v S ⊆ X :=
    insert_subset hvm (union_subset inter_subset_right inter_subset_right)
  have hd : Disjoint (firstNeighbors r v ∩ X) (neutral r v ∩ X) :=
    disjoint_left.mpr fun _ h k => (mem_neutral.mp (mem_inter.mp k).1).2.1 (mem_firstNeighbors.mp (mem_inter.mp h).1)
  have hn : v ∉ S := by simp [S, hr.loopless v]
  have hh := card_le_card hs
  rw [card_insert_of_notMem hn, show S = _ from rfl, card_union_of_disjoint hd] at hh
  exact ⟨v,hvm,by omega⟩

/-- A nonempty set with no outgoing edge has at least 2d + 1 members. -/
theorem closed_size (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (ho : ∀ v, d ≤ (firstNeighbors r v).card) {X : Finset V}
    (hX : X.Nonempty) (hc : ClosedOut r X) : 2*d+1 ≤ X.card := by
  classical
  obtain ⟨v,hv,hh⟩ := internal hr ht hX
  have hvx : firstNeighbors r v ⊆ X := fun _ h => hc hv (mem_firstNeighbors.mp h)
  rw [inter_eq_left.mpr hvx] at hh
  have := ho v
  omega

/-- An omitted vertex would need at least d vertices in the complement. -/
theorem no_omission (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (hi : ∀ v, d ≤ (incoming r v).card + 1) {X : Finset V}
    (hs : 2*d+1 ≤ X.card) (hc : ClosedOut r X) : X = univ := by
  classical
  apply eq_univ_of_forall
  intro y
  by_contra hy
  have h : Disjoint X (insert y (incoming r y)) := by
    apply disjoint_left.mpr
    intro x hx hxy
    rcases mem_insert.mp hxy with rfl | hxy
    · exact hy hx
    exact hy (hc hx (mem_incoming.mp hxy))
  have hh := card_le_univ (X ∪ insert y (incoming r y))
  rw [card_union_of_disjoint h, card_insert_of_notMem (by simp [hr.loopless y])] at hh
  have := hi y
  omega

/-- At indegree at least d−1, every vertex would receive an edge from a vertex
of outdegree exactly d and indegree exactly d−1. -/
theorem boundary [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ v, d ≤ (incoming r v).card + 1) :
    Fintype.card V = 3*d ∧
      ∀ x, ∃ v, r v x ∧ (firstNeighbors r v).card = d ∧ (incoming r v).card + 1 = d := by
  have hb (v : V) : (neutral r v).card ≤ (firstNeighbors r v).card := by
    have := partition hr v
    have h₁ := ho v
    have h₂ := hi v
    omega
  obtain ⟨X, hX, hc, htight⟩ := closed_cover hr ht hb
  obtain ⟨v, hv, _⟩ := hX (fun _ => 0)
  have hpos := Fintype.card_pos (α := V)
  have hx : X.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < d)
    ((ho v).trans (card_le_card hv)))
  have he := no_omission hr hn hi (closed_size hr ht ho hx hc) hc
  have h (x : V) : ∃ u, r u x ∧ Fintype.card V = 3*d ∧
      (firstNeighbors r u).card = d ∧ (incoming r u).card + 1 = d := by
    obtain ⟨u, hu, hux⟩ := htight x (he.symm ▸ mem_univ x)
    have h₀ := partition hr u
    unfold Tight at hu
    have h₁ := ho u
    have h₂ := hi u
    exact ⟨u, hux, by omega, by omega, by omega⟩
  obtain ⟨_, _, heq, _⟩ := h v
  refine ⟨heq, fun x => ?_⟩
  obtain ⟨u, hu, _, hdeg⟩ := h x
  exact ⟨u, hu, hdeg⟩

end
end Triangle
