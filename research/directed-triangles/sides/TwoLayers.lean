import Escape

/-! Vertices reaching a cross target must have many predecessors,
unless their one-step predecessor set already covers the side. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {B D J : Finset V}

omit [Fintype V] in
theorem weight_diff [DecidableEq V] (p : V → ℤ) (sub : D ⊆ J) :
    weight p (J \ D) + weight p D = weight p J := sum_sdiff sub

omit [Fintype V] in
theorem weight_mono (hp : ∀ i, 0 ≤ p i) (sub : D ⊆ J) :
    weight p D ≤ weight p J := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hp i

theorem Single.layers (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : J ⊆ incoming r x) (dj : D ⊆ J)
    (cover : ∀ i, r i x → ∀ u, r y u → r i u → i ∈ J)
    (enter : ∀ i, r i x → ∀ j ∈ D, r i j → i ∈ J)
    (low : weight p J < weight p (incoming r x)) :
    excessL r p a x + 3*weight p D ≤ 2*weight p J := by
  classical
  let A := incoming r x \ J
  have ax : x ∉ A := fun e => k.oriented.loopless x (mem_incoming.mp (mem_sdiff.mp e).1)
  have ne : A.Nonempty := by
    by_contra hn
    have b := weight_diff p sub
    change weight p A + _ = _ at b
    rw [not_nonempty_iff_eq_empty.mp hn] at b
    exact low.ne (by simpa [weight] using b)
  have edge (i) (hi : i ∈ A) (v) (iv : r i v) : v ∈ A ∨ v ∈ insert x (J \ D) := by
    obtain ⟨hx,n⟩ := mem_sdiff.mp hi
    have ix := mem_incoming.mp hx
    by_cases e : v = x
    · exact .inr (mem_insert.mpr (.inl e))
    have vy : v ≠ y := by rintro rfl;exact different k.oriented ix ((h.flip k i).mp iv)
    have vx := (h.split k v e vy).resolve_right (fun yu => n (cover i ix v yu iv))
    by_cases j : v ∈ J
    · exact .inr (mem_insert.mpr (.inr (mem_sdiff.mpr ⟨j,fun d => n (enter i ix v d iv)⟩)))
    exact .inl (mem_sdiff.mpr ⟨mem_incoming.mpr vx,j⟩)
  obtain ⟨v,_,bound⟩ := k.boundary ne (fun e => ax (e.symm ▸ mem_univ x))
    (fun i => (l.left i).le) edge
  have xn : x ∉ J \ D := fun t =>
    k.oriented.loopless x (mem_incoming.mp (sub (mem_sdiff.mp t).1))
  rw [l.out,sum_insert xn] at bound
  have f := weight_diff p dj
  have g := weight_diff p sub
  unfold A at bound
  unfold excessL weight at *
  omega

theorem Single.two_layers (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (bs : B ⊆ incoming r x) (dj : D ⊆ J) (js : J ⊆ incoming r x)
    (cover : ∀ i, r i x → ∀ u, r y u → r i u → i ∈ B ∨ i ∈ D)
    (enter : ∀ i, r i x → ∀ j ∈ D, r i j → i ∈ J)
    (low : weight p B + weight p J < weight p (incoming r x)) :
    5*excessL r p a x ≤ 10*weight p B + 4*weight p J := by
  classical
  have hp (i) := (l.left i).le
  have one := h.hit k l (B ∪ D) (union_subset bs (dj.trans js))
    (fun i ix u yu iu => mem_union.mpr (cover i ix u yu iu))
  have two := h.layers k l (union_subset bs js) (dj.trans subset_union_right)
    (fun i ix u yu iu => mem_union.mpr ((cover i ix u yu iu).imp_right (fun t => dj t)))
    (fun i ix j t ij => mem_union.mpr (.inr (enter i ix j t ij)))
    ((weight_union hp B J).trans_lt low)
  have := weight_union hp B D
  have := weight_union hp B J
  omega

end
end Triangle.Strict
