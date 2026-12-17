import Return

/-! The three successors are linearly ordered. One neutral vertex
sends to both predecessors of x. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x a b c d e : V}

theorem Frame.via_out (f : Frame r x) (xa : r x a) (xb : r x b) (nab : b ∈ neutral r a) :
    ∃ v, r x v ∧ r a v ∧ r v b := by
  obtain ⟨v,av,vb⟩ := f.via nab
  have xv := (two_steps f.oriented f.free xa av).resolve_right fun n =>
    f.noReturn n xb vb
  exact ⟨v,xv,av,vb⟩

theorem Frame.ordered (f : Frame r x) :
    ∃ a b c, r x a ∧ r x b ∧ r x c ∧ r a b ∧ r a c ∧ r b c := by
  classical
  obtain ⟨c,xc,stop⟩ := f.sink
  have toC (i) (xi : r x i) (ne : i ≠ c) : r i c := by
    by_contra t
    obtain ⟨v,xv,cv,_⟩ := f.via_out xc xi (mem_neutral.mpr ⟨ne,stop _ xi,t⟩)
    exact stop v xv cv
  have tw : ((firstNeighbors r x).erase c).card = 2 := by
    have := card_erase_add_one (mem_firstNeighbors.mpr xc)
    have := f.three
    omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp tw
  have ea : a ∈ (firstNeighbors r x).erase c := by rw [eq];simp
  have eb : b ∈ (firstNeighbors r x).erase c := by rw [eq];simp
  obtain ⟨ac,xa'⟩ := mem_erase.mp ea
  obtain ⟨bc,xb'⟩ := mem_erase.mp eb
  have xa := mem_firstNeighbors.mp xa'
  have xb := mem_firstNeighbors.mp xb'
  by_cases h : r a b
  · exact ⟨a,b,c,xa,xb,xc,h,toC a xa ac,toC b xb bc⟩
  by_cases g : r b a
  · exact ⟨b,a,c,xb,xa,xc,g,toC b xb bc,toC a xa ac⟩
  obtain ⟨v,xv,av,vb⟩ := f.via_out xa xb (mem_neutral.mpr ⟨ab.symm,h,g⟩)
  have t := cover_three f.three xa' xb' (mem_firstNeighbors.mpr xc)
    ab ac bc (mem_firstNeighbors.mpr xv)
  rcases t with rfl|rfl|rfl
  · exact False.elim (f.oriented.loopless _ av)
  · exact False.elim (f.oriented.loopless _ vb)
  exact False.elim (stop _ xb vb)

theorem Frame.sends_both (f : Frame r x) (hd : d ∈ neutral r x)
    (he : e ∈ neutral r x) (de : d ≠ e) (no : ¬r e d) :
    ∀ i, r i x → r e i := by
  have out {i} (ei : r e i) : r i x := by
    by_contra n
    have ix : i ≠ x := fun t => (mem_neutral.mp he).2.2 (t ▸ ei)
    have xi : ¬r x i := fun xi => f.noReturn he xi ei
    rcases cover_two f.twoN hd he de (mem_neutral.mpr ⟨ix,xi,n⟩) with rfl|rfl
    · exact no ei
    exact f.oriented.loopless _ ei
  obtain ⟨i,ei,_⟩ := f.branch e x
  obtain ⟨j,ej,ji⟩ := f.branch e i
  intro w wx
  rcases cover_two f.twoI (mem_incoming.mpr (out ej)) (mem_incoming.mpr (out ei))
    ji (mem_incoming.mpr wx) with rfl|rfl <;> assumption

end
end Triangle.Strict
