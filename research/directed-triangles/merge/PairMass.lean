import Absorption

/-! Any pair has a quantitative amount of private successor weight.
The same statement holds for the reversed graph with q. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

theorem Least.pair_common (k : Least r) (l : Levels r p q a) (ne : x ≠ y) :
    p x + p y + 3*weight p (firstNeighbors r x ∩ firstNeighbors r y) ≤ ∑ i, p i := by
  have n : 2 ≤ ({x,y} : Finset V).card := by simp [ne]
  have g := k.biclique l (M := firstNeighbors r x ∩ firstNeighbors r y) n
    (by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_firstNeighbors.mp (mem_inter.mp hj).1
      exact mem_firstNeighbors.mp (mem_inter.mp hj).2)
  simpa [weight,ne] using g

theorem Least.pair_union (k : Least r) (l : Levels r p q a) (ne : x ≠ y) :
    (∑ i, p i) + 2*a ≤ 3*weight p (firstNeighbors r x ∪ firstNeighbors r y) := by
  have c := k.pair_common l ne
  have d := l.out x
  have e := l.out y
  rw [formula] at d e
  have f : weight p (firstNeighbors r x ∪ firstNeighbors r y) +
      weight p (firstNeighbors r x ∩ firstNeighbors r y) =
      weight p (firstNeighbors r x) + weight p (firstNeighbors r y) := sum_union_inter
  unfold weight at *
  omega

theorem Least.pair_private (k : Least r) (l : Levels r p q a) (ne : x ≠ y) :
    p y + a ≤ 3*weight p (firstNeighbors r x \ firstNeighbors r y) := by
  have e : firstNeighbors r x \ (firstNeighbors r x ∩ firstNeighbors r y) =
      firstNeighbors r x \ firstNeighbors r y := by ext; simp
  have b := weight_diff p (inter_subset_left :
      firstNeighbors r x ∩ firstNeighbors r y ⊆ firstNeighbors r x)
  rw [e] at b
  have c := k.pair_common l ne
  have d := l.out x
  rw [formula] at d
  change 3*weight p (firstNeighbors r x) + p x - (∑ i, p i) = a at d
  omega

theorem Least.pair_predecessors (k : Least r) (l : Levels r p q a) (ne : x ≠ y) :
    q y + a ≤ 3*weight q (incoming r x \ incoming r y) :=
  k.reverse.pair_private l.reverse ne

theorem Least.arc_private (k : Least r) (l : Levels r p q a) (xy : r x y) :
    p x + a ≤ 3*weight p (firstNeighbors r y ∩ neutral r x) := by
  have e : firstNeighbors r y \ firstNeighbors r x = firstNeighbors r y ∩ neutral r x := by
    ext z
    rw [mem_sdiff,mem_inter]
    exact ⟨fun d => ⟨d.1,(two_steps k.oriented k.free xy
      (mem_firstNeighbors.mp d.1)).resolve_left (fun a => d.2 (mem_firstNeighbors.mpr a))⟩,
      fun d => ⟨d.1,fun t => (mem_neutral.mp d.2).2.1 (mem_firstNeighbors.mp t)⟩⟩
  rw [← e]
  exact k.pair_private l (different k.oriented xy).symm

theorem Least.head_cap (k : Least r) (l : Levels r p q a) (n : 2 ≤ (incoming r x).card) :
    weight p (incoming r x) + 3*p x ≤ ∑ i, p i := by
  have g := k.biclique l (M := {x}) n (by
    intro i hi j hj
    rw [mem_singleton.mp hj]
    exact mem_incoming.mp hi)
  simpa only [weight,sum_singleton] using g

end
end Triangle.Strict
