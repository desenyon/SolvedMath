import TwoParts

/-! An arbitrary subset of L retains its original weights. A subset
of U may be assigned any nonnegative test weights. Charge edges into
the discarded part of L only when they would not close a triangle. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y i : V}
  {p q w : V → ℤ} {a : ℤ} {S D : Finset V}

def permitted (r : V → V → Prop) (y : V) (B : Finset V) (i : V) :=
  B.filter fun j => ∀ u, r y u → r u i → ¬r j u

theorem Single.cross_cut (h : Single r x y) (k : Packed r)
    (s : S ⊆ incoming r x) (d : D ⊆ firstNeighbors r y) :
    Disjoint S D ∧ S ∪ D ≠ univ := by
  constructor
  · intro A hs hd j hj
    exact False.elim (k.free ⟨x,y,j,h.edge,mem_firstNeighbors.mp (d (hd hj)),
      mem_incoming.mp (s (hs hj))⟩)
  intro eq
  rcases mem_union.mp (eq.symm ▸ mem_univ x : x ∈ S ∪ D) with m|m
  · exact k.oriented.loopless x (mem_incoming.mp (s m))
  exact k.oriented.asymmetric h.edge (mem_firstNeighbors.mp (d m))

theorem Single.account (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (s : S ⊆ incoming r x) (hi : i ∈ S) :
    weight p (incoming r x) + excessL r p a x ≤
      3*(weight p (portion r S i) + weight p (permitted r y (incoming r x \ S) i) +
        weight p (portion r (firstNeighbors r y) i)) + p i := by
  let B := permitted r y (incoming r x \ S) i
  let A := portion r S i
  let C := portion r (firstNeighbors r y) i
  have hp (j) := (l.left j).le
  have into : firstNeighbors r i ⊆ ((A ∪ B) ∪ C) ∪ {x} := by
    intro j hj
    have ij := mem_firstNeighbors.mp hj
    by_cases jx : j = x
    · exact mem_union.mpr (.inr (mem_singleton.mpr jx))
    have jy : j ≠ y := by
      rintro rfl
      exact different k.oriented (mem_incoming.mp (s hi)) ((h.flip k i).mp ij)
    refine mem_union.mpr (.inl (mem_union.mpr ?_))
    rcases h.split k j jx jy with e|e
    · left
      by_cases js : j ∈ S
      · exact mem_union.mpr (.inl (mem_portion.mpr ⟨js,ij⟩))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_incoming.mpr e,js⟩,
        fun u _ ui ju => k.free ⟨i,j,u,ij,ju,ui⟩⟩))
    exact .inr (mem_portion.mpr ⟨mem_firstNeighbors.mpr e,ij⟩)
  have le := (weight_mono hp into).trans (weight_union hp _ _)
  have b := weight_union hp A B
  have c := weight_union hp (A ∪ B) C
  have one : weight p {x} = p x := sum_singleton _ _
  have d := l.out i
  rw [formula] at d
  change 3*weight p (firstNeighbors r i) + p i - (∑ j, p j) = a at d
  change _ ≤ 3*(weight p A + weight p B + weight p C) + p i
  unfold excessL
  omega

theorem Single.reweight (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (s : S ⊆ incoming r x) (d : D ⊆ firstNeighbors r y) (ne : (S ∪ D).Nonempty)
    (hw : ∀ i, 0 ≤ w i) :
    (∃ i ∈ S, excessL r p a x + weight p (incoming r x \ S) +
      3*weight w (portion r D i) ≤ 3*weight p (portion r (firstNeighbors r y) i) +
      3*weight p (permitted r y (incoming r x \ S) i) + weight w D) ∨
    (∃ u ∈ D, 3*(weight p (portion r S u) + weight w (portion r D u)) + w u ≤
      weight p S + weight w D) := by
  obtain ⟨dis,proper⟩ := h.cross_cut k s d
  rcases k.two_parts (fun i => (l.left i).le) hw dis ne proper with ⟨i,hi,b⟩|b
  · refine .inl ⟨i,hi,?_⟩
    have c := h.account k l s hi
    have e := weight_diff p s
    omega
  exact .inr b

end
end Triangle.Strict
