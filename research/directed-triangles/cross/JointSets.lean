import Internal

/-! A two-layer estimate with a correction for sources that send
elsewhere. It remains valid when the second layer fills L. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

def joined (r : V → V → Prop) (x y : V) (D : Finset V) :=
  crossInto r x (firstNeighbors r y) ∪ uncovered r x D

def elsewhere (r : V → V → Prop) (x y : V) (D : Finset V) :=
  crossInto r x (firstNeighbors r y) \ crossInto r x D

def charge (r : V → V → Prop) (p : V → ℤ) (x y : V) (D : Finset V) :=
  4*weight p (joined r x y D) + 6*weight p (elsewhere r x y D)

theorem Single.total_cost (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    excessL r p a x ≤ 2*weight p (crossInto r x (firstNeighbors r y)) :=
  h.hit k l _ (filter_subset _ _)
    (fun _ ix u yu iu => mem_filter.mpr ⟨mem_incoming.mpr ix,u,mem_firstNeighbors.mpr yu,iu⟩)

theorem Single.charged (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : D ⊆ firstNeighbors r y) :
    4*excessL r p a x + lossU r p a x y ≤ charge r p x y D := by
  let A := crossInto r x (firstNeighbors r y)
  let C := crossInto r x D
  let J := joined r x y D
  have hp (i) := (l.left i).le
  have ca : C ⊆ A := by
    intro i hi
    obtain ⟨ix,u,hu,iu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ix,u,sub hu,iu⟩
  have e : weight p (elsewhere r x y D) + weight p C = weight p A := weight_diff p ca
  have z : 0 ≤ weight p (elsewhere r x y D) := sum_nonneg fun i _ => hp i
  have s : J ⊆ incoming r x := by
    refine union_subset (filter_subset _ _) ?_
    intro i hi
    obtain ⟨u,_,ix,_⟩ := mem_uncovered.mp hi
    exact mem_incoming.mpr ix
  obtain ⟨eq,_,ez,_⟩ := h.arithmetic k l
  have ap := l.pos
  change _ ≤ 4*weight p J + _
  by_cases low : weight p J < weight p (incoming r x)
  · have cover (i) (ix : r i x) (u) (yu : r y u) (iu : r i u) : i ∈ J :=
      mem_union.mpr (.inl (mem_filter.mpr ⟨mem_incoming.mpr ix,u,mem_firstNeighbors.mpr yu,iu⟩))
    have enter (i) (ix : r i x) (j) (hj : j ∈ C) (ij : r i j) : i ∈ J := by
      obtain ⟨_,u,hu,ju⟩ := mem_filter.mp hj
      exact mem_union.mpr (.inr (mem_uncovered.mpr ⟨u,hu,ix,fun ui => k.free ⟨i,j,u,ij,ju,ui⟩⟩))
    have bound := h.layers k l s (ca.trans subset_union_left) cover enter low
    have cost : excessL r p a x ≤ 2*weight p A := h.total_cost k l
    omega
  have := h.side_gap k l
  omega

end
end Triangle.Strict
