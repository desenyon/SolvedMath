import Residual

/-! A single-successor pair forces a large rise at the tail and
a large fall at the head. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

theorem Single.out_sum (h : Single r x y) (p : V → ℤ) : massOut r p x = p y := by
  classical
  have e : firstNeighbors r x = {y} := by ext v;rw [mem_firstNeighbors,h v,mem_singleton]
  rw [massOut,e,sum_singleton]

theorem Single.lower (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    a + p y ≤ 2*p x := by
  classical
  let S := univ \ ({x,y} : Finset V)
  have mem (i) : i ∈ S ↔ i ≠ x ∧ i ≠ y := by simp [S]
  have ne : S ≠ univ := fun e => ((mem x).mp (e.symm ▸ mem_univ x)).1 rfl
  have hs : S.Nonempty := by
    obtain ⟨z,hz⟩ := card_pos.mp (k.good.out y)
    have yz := mem_firstNeighbors.mp hz
    exact ⟨z,(mem z).mpr ⟨(apart k.oriented h.edge yz).symm,(different k.oriented yz).symm⟩⟩
  have hc (i) (hi : i ∈ S) (v) (iv : r i v) : v ∈ S ∨ v ∈ ({x} : Finset V) := by
    by_cases e : v = x
    · exact .inr (mem_singleton.mpr e)
    refine .inl ((mem v).mpr ⟨e,?_⟩)
    rintro rfl
    exact ((mem i).mp hi).1 ((h.flip k i).mp iv)
  obtain ⟨v,_,hv⟩ := k.boundary hs ne (fun i => (l.left i).le) hc
  rw [l.out,sum_singleton] at hv
  have xy := different k.oriented h.edge
  have t := sum_sdiff (f := p) (subset_univ ({x,y} : Finset V))
  rw [sum_insert (by simpa using xy : x ∉ ({y} : Finset V)),sum_singleton] at t
  unfold S at hv
  omega

theorem Single.interval (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    (∑ i, p i) + 4*a ≤ 7*p x ∧ 20*p x + 22*a ≤ 5*(∑ i, p i) ∧
    5*(∑ i, p i) + 14*a ≤ 20*p y := by
  have c := k.incoming_bound (fun i => (l.left i).le) (fun i => (l.out i).ge) y
  rw [l.out,(h.flip k).out_sum p] at c
  have b := h.lower k l
  have u := l.out x
  have v := l.out y
  rw [formula] at u v
  have t := h.out_sum p
  unfold massOut at t c
  omega

theorem Single.rise (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    9*a ≤ 5*(q x-p x) ∧ 9*a ≤ 5*(p y-q y) ∧ 9*a ≤ 5*dist p q := by
  have m := h.interval k l
  have n := (h.flip k).interval k.reverse l.reverse
  have e : Strict.rise p q x ≤ dist p q :=
    single_le_sum (f := Strict.rise p q) (fun _ _ => le_max_left _ _) (mem_univ x)
  have t := l.same
  unfold Strict.rise at e
  omega

end
end Triangle.Strict
