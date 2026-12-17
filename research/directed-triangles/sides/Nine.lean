import Order

/-! The incoming witnesses for the first two successors exhaust
the predecessor pair. This contradicts a two-step path back to x. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x a b c d e : V}

theorem Frame.witnesses (f : Frame r x) (xa : r x a) (xb : r x b) (xc : r x c)
    (ab : r a b) (ac : r a c) (bc : r b c) :
    ∃ i j, i ≠ j ∧ r i x ∧ r j x ∧ r i a ∧ r j b := by
  obtain ⟨i,ia,nib⟩ := f.reflects.private_in f.oriented ab
  obtain ⟨j,jb,njc⟩ := f.reflects.private_in f.oriented bc
  have cases (v) (xv : r x v) : v = a ∨ v = b ∨ v = c :=
    cover_three f.three (mem_firstNeighbors.mpr xa) (mem_firstNeighbors.mpr xb)
      (mem_firstNeighbors.mpr xc) (different f.oriented ab) (different f.oriented ac)
      (different f.oriented bc) (mem_firstNeighbors.mpr xv)
  have ix : r i x := by
    by_contra n
    have ne : i ≠ x := fun e => nib (e.symm ▸ xb)
    have xi : r x i := Classical.byContradiction fun h =>
      f.noReturn (mem_neutral.mpr ⟨ne,h,n⟩) xa ia
    rcases cases i xi with rfl|rfl|rfl
    · exact f.oriented.loopless _ ia
    · exact f.oriented.asymmetric ab ia
    exact f.oriented.asymmetric ac ia
  have jx : r j x := by
    by_contra n
    have ne : j ≠ x := fun e => njc (e.symm ▸ xc)
    have xj : r x j := Classical.byContradiction fun h =>
      f.noReturn (mem_neutral.mpr ⟨ne,h,n⟩) xb jb
    rcases cases j xj with rfl|rfl|rfl
    · exact njc ac
    · exact f.oriented.loopless _ jb
    exact f.oriented.asymmetric bc jb
  exact ⟨i,j,fun e => nib (e.symm ▸ jb),ix,jx,ia,jb⟩

theorem Frame.clash (f : Frame r x) (hd : d ∈ neutral r x)
    (he : e ∈ neutral r x) (de : d ≠ e) (no : ¬r e d) : False := by
  obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc⟩ := f.ordered
  obtain ⟨i,j,ij,ix,jx,ia,jb⟩ := f.witnesses xa xb xc ab ac bc
  have push (v w) (xv : r x v) (wx : r w x) (wv : r w v) : r v d := by
    obtain ⟨t,ht,vt⟩ := f.private_out xv
    have ne : t ≠ e := fun m => f.free ⟨e,w,v,f.sends_both hd he de no w wx,wv,m ▸ vt⟩
    have eq := (cover_two f.twoN hd he de ht).resolve_right ne
    exact eq ▸ vt
  have ad := push a i xa ix ia
  have bd := push b j xb jx jb
  obtain ⟨t,dt,tx⟩ := f.via (neutral_swap hd)
  rcases cover_two f.twoI (mem_incoming.mpr ix) (mem_incoming.mpr jx) ij
    (mem_incoming.mpr tx) with rfl|rfl
  · exact f.free ⟨d,_,a,dt,ia,ad⟩
  exact f.free ⟨d,_,b,dt,jb,bd⟩

theorem Frame.impossible (f : Frame r x) : False := by
  classical
  obtain ⟨d,e,de,eq⟩ := card_eq_two.mp f.twoN
  have hd : d ∈ neutral r x := by rw [eq];simp
  have he : e ∈ neutral r x := by rw [eq];simp
  by_cases t : r e d
  · exact f.clash he hd de.symm (f.oriented.asymmetric t)
  exact f.clash hd he de t

theorem Packed.nine [Nonempty V] (k : Packed r) : 9 ≤ Fintype.card V := by
  have := k.finalClass.size
  by_contra! low
  obtain ⟨x,f⟩ := k.frame (by omega)
  exact f.impossible

theorem eight_infeasible [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 8) : ¬Feasible r := by
  classical
  intro hf
  have hn : ¬WeightedCase := fun h => ht (h V r hr hf)
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  have := k.small V r ⟨hr,ht,hf⟩
  have := k.nine
  omega

end
end Triangle.Strict
