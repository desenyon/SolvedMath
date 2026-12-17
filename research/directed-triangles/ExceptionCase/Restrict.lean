import ExceptionCase.Connected

/-! Delete any set of vertices hit at most once by each remaining vertex. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {H : Finset V}

def inside (r : V → V → Prop) (H : Finset V) (u v : H) : Prop := r u v

/-- Vertices of H have both degrees large. No one of them sends two edges outside. -/
structure Region (r : V → V → Prop) (d : ℕ) (H : Finset V) : Prop where
  nonempty : H.Nonempty
  high : ∀ v ∈ H, d ≤ (firstNeighbors r v).card ∧ d ≤ (incoming r v).card
  unique : ∀ v ∈ H, ∀ a b, a ∉ H → b ∉ H → r v a → r v b → a = b

/-- A tight row has exactly one target outside. Every other outside vertex
sends an edge into this row. -/
def Gate (r : V → V → Prop) (d : ℕ) (H : Finset V) (u a : V) : Prop :=
  a ∉ H ∧ r u a ∧ RegularAt r d u ∧ ∀ b, b ∉ H → b ≠ a → r b u

omit [Fintype V] in
theorem inside_oriented (hr : IsOriented r) (H : Finset V) : IsOriented (inside r H) :=
  IsOriented.of_asymmetric fun h => hr.asymmetric h

omit [Fintype V] in
theorem inside_free (ht : ¬HasTriangle r) (H : Finset V) : ¬HasTriangle (inside r H) := by
  rintro ⟨a,b,c,h₁,h₂,h₃⟩
  exact ht ⟨a,b,c,h₁,h₂,h₃⟩

variable [DecidableEq V]

theorem inside_out (r : V → V → Prop) (H : Finset V) (u : H) :
    (firstNeighbors (inside r H) u).card = (firstNeighbors r u ∩ H).card := by
  have he : firstNeighbors (inside r H) u =
      (firstNeighbors r u).subtype (fun t => t ∈ H) := by
    ext v
    simp [inside]
  rw [he,card_subtype]
  congr 1

theorem inside_neutral (r : V → V → Prop) (H : Finset V) (u : H) :
    (neutral (inside r H) u).card = (neutral r u ∩ H).card := by
  have he : neutral (inside r H) u =
      (neutral r u).subtype (fun t => t ∈ H) := by
    ext v
    simp [inside]
  rw [he,card_subtype]
  congr 1

omit [DecidableEq V] in
theorem Region.row (h : Region r d H) (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (u : H) :
    d ≤ (firstNeighbors (inside r H) u).card + 1 ∧
    Fintype.card H ≤ (incoming (inside r H) u).card + 2*d ∧
    (neutral (inside r H) u).card ≤ (firstNeighbors (inside r H) u).card ∧
    (Tight (inside r H) u → Fintype.card V = 3*d ∧ ∃ a, Gate r d H u a) := by
  classical
  have ho := inside_out r H u
  have hz := inside_neutral r H u
  have hu := h.high u u.property
  have hp := partition hr u
  have hp' := partition (inside_oriented hr H) u
  have hle : (firstNeighbors r u \ H).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha',ha⟩ := mem_sdiff.mp ha
    obtain ⟨hb',hb⟩ := mem_sdiff.mp hb
    exact h.unique u u.property a b ha hb (mem_firstNeighbors.mp ha') (mem_firstNeighbors.mp hb')
  have ht := card_sdiff_add_card_inter (firstNeighbors r u) H
  have hsub : neutral r u ∩ H ⊆ neutral r u := inter_subset_left
  have hzle := card_le_card hsub
  refine ⟨by omega,by omega,by omega,?_⟩
  intro he
  unfold Tight at he
  have hzs : neutral r u ⊆ H :=
    inter_eq_left.mp (eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (firstNeighbors r u \ H).card)
  obtain ⟨ha₁,ha₂⟩ := mem_sdiff.mp ha
  have hua := mem_firstNeighbors.mp ha₁
  refine ⟨by omega,a,ha₂,hua,⟨by omega,by omega⟩,?_⟩
  intro b hb hba
  by_contra hbu
  have hne : b ≠ (u : V) := fun eq => hb (eq.symm ▸ u.property)
  have hub : ¬ r u b := fun hub => hba (h.unique u u.property b a hb ha₂ hub hua)
  exact hb (hzs (mem_neutral.mpr ⟨hne,hub,hbu⟩))

end
end Triangle
