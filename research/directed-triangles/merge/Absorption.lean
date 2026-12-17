import OneVertex

/-! A general necessary condition after deleting two or more vertices.
There is no degree-one hypothesis. An auxiliary vertex compensates
for the deleted targets of rows in A. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q : V → ℤ} {a c : ℤ} {B A M : Finset V}

theorem Levels.deletion_row (l : Levels r p q a) (i : V) (B : Finset V) :
    3*weight p (portion r (univ \ B) i) + 3*weight p (portion r B i) + p i =
      weight p (univ \ B) + weight p B + a := by
  have d : Disjoint (univ \ B) B :=
    disjoint_left.mpr fun _ m b => (mem_sdiff.mp m).2 b
  have eq : portion r (univ \ B) i ∪ portion r B i = firstNeighbors r i := by
    ext j
    simp only [mem_union,mem_portion,mem_sdiff,mem_univ,mem_firstNeighbors]
    tauto
  have dd : Disjoint (portion r (univ \ B) i) (portion r B i) :=
    d.mono (filter_subset _ _) (filter_subset _ _)
  have m : weight p (portion r (univ \ B) i) + weight p (portion r B i) =
      weight p (firstNeighbors r i) := by unfold weight;rw [← sum_union dd,eq]
  have n : weight p (univ \ B) + weight p B = ∑ j, p j := weight_diff p (subset_univ B)
  have z := l.out i
  rw [formula] at z
  change 3*weight p (firstNeighbors r i) + p i - (∑ j, p j) = a at z
  omega

theorem Least.absorb (k : Least r) (l : Levels r p q a) (many : 2 ≤ B.card)
    (hc : 0 < c) (m : M ⊆ univ \ B) (dis : Disjoint A M)
    (cut : ∀ i ∈ M, ∀ j ∈ A, ¬r i j)
    (pay : ∀ i ∈ univ \ B, 3*weight p (portion r B i) + c <
      weight p B + a + 3*(if i ∈ A then c else 0)) :
    3*weight p M ≤ weight p (univ \ B) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have nx : x ∉ univ \ B := fun e => (mem_sdiff.mp e).2 hx
  have proper : insert x (univ \ B) ≠ univ := by
    intro e
    have f := congrArg Finset.card e
    rw [card_insert_of_notMem nx,card_sdiff_of_subset (subset_univ B)] at f
    have := card_le_card (subset_univ B)
    omega
  rcases k.one_vertex l.left hc nx proper m dis cut with h|⟨i,hi,b⟩
  · exact h
  have s := pay i hi
  have t := l.deletion_row i B
  omega

/-- A vertex can receive from all tails touching B, and send to any
set M of common successors of B. -/
theorem Least.biclique (k : Least r) (l : Levels r p q a) (many : 2 ≤ B.card)
    (edges : ∀ i ∈ B, ∀ j ∈ M, r i j) :
    weight p B + 3*weight p M ≤ ∑ i, p i := by
  let A := univ.filter fun i => ∃ j ∈ B, r i j
  have hp := l.left
  have ne := card_pos.mp (show 0 < B.card by omega)
  have hc : 0 < weight p B := sum_pos (fun i _ => hp i) ne
  have m : M ⊆ univ \ B := fun i hi => mem_sdiff.mpr
    ⟨mem_univ _,fun ib => k.oriented.loopless i (edges i ib i hi)⟩
  have dis : Disjoint A M := by
    refine disjoint_left.mpr ?_
    intro i ia im
    obtain ⟨_,j,jb,ij⟩ := mem_filter.mp ia
    exact k.oriented.asymmetric ij (edges j jb i im)
  have cut (i) (im : i ∈ M) (j) (ja : j ∈ A) (ij : r i j) : False := by
    obtain ⟨_,u,ub,ju⟩ := mem_filter.mp ja
    exact k.free ⟨i,j,u,ij,ju,edges u ub i im⟩
  have pay (i) (_ : i ∈ univ \ B) : 3*weight p (portion r B i) + weight p B <
      weight p B + a + 3*(if i ∈ A then weight p B else 0) := by
    have ap := l.pos
    split
    · have sub : portion r B i ⊆ B := filter_subset _ _
      have := weight_mono (fun i => (hp i).le) sub
      omega
    next n =>
      have e : portion r B i = ∅ := eq_empty_of_forall_notMem fun j hj =>
        n (mem_filter.mpr ⟨mem_univ _,j,mem_portion.mp hj⟩)
      simp [e,weight,ap]
  have g := k.absorb l many hc m dis cut pay
  have t : weight p (univ \ B) + weight p B = ∑ i, p i := weight_diff p (subset_univ B)
  omega

end
end Triangle.Strict
