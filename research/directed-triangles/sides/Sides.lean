import Narrow

/-! Notation for the two sides of a single-successor pair.
The incoming side of the tail is L and the outgoing side of the
head is U. They partition the remaining vertices. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

def weight (p : V → ℤ) (S : Finset V) := ∑ i ∈ S, p i

def excessL (r : V → V → Prop) (p : V → ℤ) (a : ℤ) (x : V) :=
  (∑ i, p i) + a - 3*p x - weight p (incoming r x)
def lossU (r : V → V → Prop) (p : V → ℤ) (a : ℤ) (x y : V) :=
  3*weight p (incoming r x) + weight p (firstNeighbors r y) - ((∑ i, p i)+a)

theorem Single.split (h : Single r x y) (k : Packed r) (v : V)
    (vx : v ≠ x) (vy : v ≠ y) : r v x ∨ r y v := by
  by_cases e : r v x
  · exact .inl e
  exact .inr ((h.targets k v).mpr (mem_neutral.mpr ⟨vx,fun d => vy ((h v).mp d),e⟩))

theorem Single.sides (h : Single r x y) (k : Packed r) (p : V → ℤ) :
    p x + p y + weight p (incoming r x) + weight p (firstNeighbors r y) = ∑ i, p i := by
  have u : firstNeighbors r y = neutral r x := by ext i;rw [mem_firstNeighbors,h.targets k]
  have e := triple_score k.oriented x p
  rw [formula,formula,score,← u] at e
  have g := h.out_sum p
  unfold weight
  change p x+p y+(∑ i ∈ firstNeighbors (rev r) x,p i)+_ = _
  unfold massOut at g
  omega

theorem Single.arithmetic (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    excessL r p a x = lossU r p a x y + 4*a ∧
    0 ≤ lossU r p a x y ∧ excessL r p a x ≤ weight p (firstNeighbors r y) ∧
    weight p (firstNeighbors r y) < weight p (incoming r x) := by
  have e := h.sides k p
  have u := l.out x
  have v := l.out y
  rw [formula] at u v
  have g := h.out_sum p
  have f := h.interval k l
  have t := l.pos
  unfold excessL lossU weight at *
  unfold massOut at g
  omega

theorem Single.hit (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (D : Finset V) (ds : D ⊆ incoming r x)
    (cover : ∀ i, r i x → ∀ u, r y u → r i u → i ∈ D) :
    excessL r p a x ≤ 2*weight p D := by
  classical
  let S := incoming r x \ D
  have sx : x ∉ S := fun e => k.oriented.loopless x (mem_incoming.mp (mem_sdiff.mp e).1)
  by_cases ne : S.Nonempty
  · have proper : S ≠ univ := fun e => sx (e.symm ▸ mem_univ x)
    have sub (i) (hi : i ∈ S) (v) (iv : r i v) : v ∈ S ∨ v ∈ insert x D := by
      obtain ⟨ix,nd⟩ := mem_sdiff.mp hi
      have ix' := mem_incoming.mp ix
      by_cases vx : v = x
      · exact .inr (mem_insert.mpr (.inl vx))
      have vy : v ≠ y := by
        rintro rfl
        exact different k.oriented ix' ((h.flip k i).mp iv)
      have g := (h.split k v vx vy).resolve_right (fun e => nd (cover i ix' v e iv))
      by_cases vd : v ∈ D
      · exact .inr (mem_insert.mpr (.inr vd))
      exact .inl (mem_sdiff.mpr ⟨mem_incoming.mpr g,vd⟩)
    obtain ⟨v,_,b⟩ := k.boundary ne proper (fun i => (l.left i).le) sub
    have nd : x ∉ D := fun e => k.oriented.loopless x (mem_incoming.mp (ds e))
    rw [l.out,sum_insert nd] at b
    have eq := sum_sdiff (f := p) ds
    unfold S at b
    unfold excessL weight
    omega
  have e := not_nonempty_iff_eq_empty.mp ne
  have eq := sum_sdiff (f := p) ds
  change (∑ i ∈ S,p i) + _ = _ at eq
  rw [e,sum_empty,zero_add] at eq
  obtain ⟨_,_,hi,hj⟩ := h.arithmetic k l
  have hz : 0 ≤ weight p (firstNeighbors r y) := sum_nonneg fun i _ => (l.left i).le
  unfold weight at *
  omega

end
end Triangle.Strict
