import OAI.Combinatorics.SecondNeighborhood.Main
import Mathlib.Data.Fintype.Sigma

/-! Weighted witnesses obtained by replacing vertices with independent sets. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

def HasTriangle (r : V → V → Prop) : Prop := ∃ a b c, r a b ∧ r b c ∧ r c a

def incoming (r : V → V → Prop) (v : V) := firstNeighbors (fun x y => r y x) v

def neutral (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact univ.filter fun u => u ≠ v ∧ ¬ r v u ∧ ¬ r u v

@[simp] theorem mem_incoming {v u : V} : u ∈ incoming r v ↔ r u v :=
  mem_firstNeighbors

@[simp] theorem mem_neutral {v u : V} :
    u ∈ neutral r v ↔ u ≠ v ∧ ¬ r v u ∧ ¬ r u v := by
  classical
  simp [neutral]

theorem partition (hr : IsOriented r) (v : V) :
    (firstNeighbors r v).card + (neutral r v).card + (incoming r v).card + 1 =
    Fintype.card V := by
  classical
  have h : ((firstNeighbors r v ∪ neutral r v) ∪ incoming r v) ∪ {v} = univ := by
    ext x
    simp only [mem_union, mem_firstNeighbors, mem_neutral, mem_incoming,
      mem_singleton, mem_univ, iff_true]
    by_cases h : x = v
    · exact Or.inr h
    by_cases hv : r v x
    · exact .inl (.inl (.inl hv))
    by_cases hx : r x v
    · exact .inl (.inr hx)
    exact .inl (.inl (.inr ⟨h, hv, hx⟩))
  have h₁ : Disjoint (firstNeighbors r v) (neutral r v) :=
    disjoint_left.mpr fun _ hx hy => (mem_neutral.mp hy).2.1 (mem_firstNeighbors.mp hx)
  have h₂ : Disjoint (firstNeighbors r v ∪ neutral r v) (incoming r v) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with ht | ht
    · exact hr.asymmetric (mem_firstNeighbors.mp ht) (mem_incoming.mp hy)
    · exact (mem_neutral.mp ht).2.2 (mem_incoming.mp hy)
  have h₃ : Disjoint ((firstNeighbors r v ∪ neutral r v) ∪ incoming r v) {v} := by
    simp [hr.loopless v]
  simpa only [card_union_of_disjoint h₃, card_union_of_disjoint h₂,
    card_union_of_disjoint h₁, card_singleton, card_univ] using congrArg Finset.card h

/-- Integer weights may vanish. The output always lies in the support. -/
theorem weighted (hr : IsOriented r) (ht : ¬HasTriangle r)
    (w : V → ℕ) (hw : ∃ v, 0 < w v) :
    ∃ v, 0 < w v ∧ (∑ x ∈ firstNeighbors r v, w x) ≤ ∑ x ∈ neutral r v, w x := by
  classical
  let B := (x : V) × Fin (w x)
  obtain ⟨a, ha⟩ := hw
  let : Nonempty B := ⟨⟨a, ⟨0, ha⟩⟩⟩
  let b : B → B → Prop := fun p q => r p.1 q.1
  have hb : IsOriented b := IsOriented.of_asymmetric fun h => hr.asymmetric h
  obtain ⟨p, hp⟩ := exists_goodVertex b hb
  refine ⟨p.1, Nat.zero_lt_of_lt p.2.isLt, ?_⟩
  let copies (s : Finset V) := s.sigma fun x => (univ : Finset (Fin (w x)))
  have hc (s : Finset V) : (copies s).card = ∑ x ∈ s, w x := by
    simp [copies, card_sigma]
  have h₁ : copies (firstNeighbors r p.1) ⊆ firstNeighbors b p := by
    intro q hq
    apply mem_firstNeighbors.mpr
    change r p.1 q.1
    exact mem_firstNeighbors.mp (mem_sigma.mp hq).1
  have h₂ : secondNeighbors b p ⊆ copies (neutral r p.1) := by
    intro q hq
    obtain ⟨_, hn, t, h₁, h₂⟩ := mem_secondNeighbors.mp hq
    apply mem_sigma.mpr
    refine ⟨mem_neutral.mpr ⟨?_, hn, fun h => ht ⟨p.1, t.1, q.1, h₁, h₂, h⟩⟩, mem_univ _⟩
    intro he
    have hh : r t.1 q.1 := h₂
    rw [he] at hh
    exact hr.asymmetric h₁ hh
  rw [← hc, ← hc]
  exact (card_le_card h₁).trans (hp.trans (card_le_card h₂))

end
end Triangle
