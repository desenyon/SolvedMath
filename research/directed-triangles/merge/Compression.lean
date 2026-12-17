import OneVertex
import Retained

/-! Merge a family of targets into a single auxiliary vertex. Its
weight is a bound on each retained source's total cost, which may
be much smaller than the total weight of the family. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a c : ℤ} {S D : Finset V}

def commonReceivers (r : V → V → Prop) (S D : Finset V) :=
  S.filter fun i => ∀ u ∈ D, r u i

theorem Single.compress (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : S ⊆ incoming r x)
    (cover : ∀ i ∈ S, portion r (firstNeighbors r y) i ⊆ D)
    (cap : ∀ i ∈ S, weight p (portion r (firstNeighbors r y) i) ≤ c) :
    excessL r p a x ≤ c + 2*weight p (incoming r x \ S) ∨
    3*weight p (commonReceivers r S D) ≤ weight p S := by
  have hp (i) := (l.left i).le
  by_cases ne : S.Nonempty
  · by_cases hc : 0 < c
    · let M := commonReceivers r S D
      let A := crossInto r x D
      have nx : x ∉ S := fun e => k.oriented.loopless x (mem_incoming.mp (sub e))
      have proper : insert x S ≠ univ := by
        intro e
        rcases mem_insert.mp (e.symm ▸ mem_univ y : y ∈ insert x S) with m|m
        · exact different k.oriented h.edge m.symm
        exact k.oriented.asymmetric h.edge (mem_incoming.mp (sub m))
      have m : M ⊆ S := filter_subset _ _
      have dis : Disjoint A M := by
        refine disjoint_left.mpr ?_
        intro i ia im
        obtain ⟨_,u,hu,iu⟩ := mem_filter.mp ia
        exact k.oriented.asymmetric iu ((mem_filter.mp im).2 u hu)
      have cut (i) (im : i ∈ M) (j) (ja : j ∈ A) (ij : r i j) : False := by
        obtain ⟨_,u,hu,ju⟩ := mem_filter.mp ja
        exact k.free ⟨i,j,u,ij,ju,(mem_filter.mp im).2 u hu⟩
      rcases k.one_vertex l.left hc nx proper m dis cut with b|⟨i,hi,b⟩
      · exact .inr b
      have cost : weight p (portion r (firstNeighbors r y) i) ≤ if i ∈ A then c else 0 := by
        split
        · exact cap i hi
        next no =>
          have e : portion r (firstNeighbors r y) i = ∅ := by
            apply eq_empty_of_forall_notMem
            exact fun j hj => no (mem_filter.mpr ⟨sub hi,j,cover i hi hj,(mem_portion.mp hj).2⟩)
          simp [e,weight]
      have d := h.account k l sub hi
      have f : permitted r y (incoming r x \ S) i ⊆ incoming r x \ S := filter_subset _ _
      have z := weight_mono hp f
      have w := weight_diff p sub
      exact .inl (by omega)
    obtain ⟨i,hi,b⟩ := h.loose_selection k l sub ne
    have := cap i hi
    exact .inl (by omega)
  right
  simp [not_nonempty_iff_eq_empty.mp ne,commonReceivers,weight]

theorem Single.compress_set (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (d : D ⊆ firstNeighbors r y) :
    excessL r p a x ≤ weight p D + 2*weight p (discard r x y D) ∨
    3*weight p (commonReceivers r (kept r x y D) D) ≤
      weight p (incoming r x) - weight p (discard r x y D) := by
  have cover (i) (hi : i ∈ kept r x y D) : portion r (firstNeighbors r y) i ⊆ D := by
    rw [kept_edges d hi]
    exact filter_subset _ _
  have e : weight p (kept r x y D) + weight p (discard r x y D) = weight p (incoming r x) :=
    weight_diff p discard_sub
  have z := h.compress k l kept_sub cover (fun i hi => weight_mono (fun j => (l.left j).le)
    (cover i hi))
  rwa [outside_kept,show weight p (kept r x y D) =
    weight p (incoming r x) - weight p (discard r x y D) by omega] at z

end
end Triangle.Strict
