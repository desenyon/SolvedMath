import EightFrame

/-! No edge from a neutral vertex back to a successor at the
three-outgoing vertex of an eight-vertex frame. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x a b c d e : V}

omit [Fintype V] in
theorem cover_two {S : Finset V} (n : S.card = 2)
    (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) {u : V} (hu : u ∈ S) : u = a ∨ u = b := by
  classical
  have sub : ({a,b} : Finset V) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  have e := eq_of_subset_of_card_le sub (by simp [ab,n])
  rwa [← e,mem_insert,mem_singleton] at hu

omit [Fintype V] in
theorem cover_three {S : Finset V} (n : S.card = 3)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {u : V} (hu : u ∈ S) : u = a ∨ u = b ∨ u = c := by
  classical
  have sub : ({a,b,c} : Finset V) ⊆ S :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have e := eq_of_subset_of_card_le sub (by simp [ab,ac,bc,n])
  rwa [← e,mem_insert,mem_insert,mem_singleton] at hu

theorem Frame.uniform (f : Frame r x) (hd : d ∈ neutral r x) (he : e ∈ neutral r x)
    (de : d ≠ e) (all : ∀ i, r x i → r i e) : r e d := by
  by_contra ned
  have out {v} (ev : r e v) : r v x := by
    by_contra nv
    have vx : v ≠ x := fun en => (mem_neutral.mp he).2.2 (en ▸ ev)
    have xv : ¬r x v := fun h => f.oriented.asymmetric ev (all v h)
    rcases cover_two f.twoN hd he de (mem_neutral.mpr ⟨vx,xv,nv⟩) with rfl|rfl
    · exact ned ev
    exact f.oriented.loopless _ ev
  obtain ⟨j,ej,_⟩ := f.branch e x
  obtain ⟨l,el,lj⟩ := f.branch e j
  have hits {v} (vx : r v x) : r e v := by
    rcases cover_two f.twoI (mem_incoming.mpr (out el)) (mem_incoming.mpr (out ej))
      lj (mem_incoming.mpr vx) with rfl|rfl <;> assumption
  have extra (v) (vx : r v x) : ∃ w, r v w ∧ (w = d ∨ r w x) := by
    obtain ⟨w,vw,wx⟩ := f.branch v x
    refine ⟨w,vw,?_⟩
    by_cases h : r w x
    · exact .inr h
    have xw : ¬r x w := fun t => f.free ⟨v,w,e,vw,all w t,hits vx⟩
    exact .inl ((cover_two f.twoN hd he de (mem_neutral.mpr ⟨wx,xw,h⟩)).resolve_right
      fun eq => f.oriented.asymmetric (hits vx) (eq ▸ vw))
  obtain ⟨v,dv,vx⟩ := f.via (neutral_swap hd)
  obtain ⟨w,vw,p⟩ := extra v vx
  have wx := p.resolve_left fun eq => f.oriented.asymmetric dv (eq ▸ vw)
  obtain ⟨z,wz,q⟩ := extra w wx
  have zx := q.resolve_left fun eq => f.free ⟨d,v,w,dv,vw,eq ▸ wz⟩
  rcases cover_two f.twoI (mem_incoming.mpr vx) (mem_incoming.mpr wx)
    (different f.oriented vw) (mem_incoming.mpr zx) with rfl|rfl
  · exact f.oriented.asymmetric vw wz
  exact f.oriented.loopless _ wz

theorem Frame.noReturn (f : Frame r x) (hd : d ∈ neutral r x) (xa : r x a) :
    ¬r d a := by
  classical
  intro da
  obtain ⟨e,he,ae⟩ := f.private_out xa
  have de := apart f.oriented da ae
  obtain ⟨b,ab,be⟩ := f.branch a e
  have xb := (two_steps f.oriented f.free xa ab).resolve_right fun t =>
    be ((cover_two f.twoN hd he de t).resolve_left fun eq => f.oriented.asymmetric da (eq ▸ ab))
  have be' : r b e := by
    obtain ⟨w,hw,bw⟩ := f.private_out xb
    rcases cover_two f.twoN hd he de hw with rfl|rfl
    · exact False.elim (f.free ⟨_,_,_,da,ab,bw⟩)
    exact bw
  obtain ⟨c,xc,stop⟩ := f.sink
  have cn {v} (cv : r c v) : v ∈ neutral r x :=
    (two_steps f.oriented f.free xc cv).resolve_left (fun h => stop v h cv)
  obtain ⟨u,cu,ue⟩ := f.branch c e
  obtain ⟨v,cv,vd⟩ := f.branch c d
  have cd : r c d := (show u = d from (cover_two f.twoN hd he de (cn cu)).resolve_right ue) ▸ cu
  have ce : r c e := (show v = e from (cover_two f.twoN hd he de (cn cv)).resolve_left vd) ▸ cv
  have ca := apart f.oriented cd da
  have cb : c ≠ b := fun eq => f.free ⟨d,a,b,da,ab,eq ▸ cd⟩
  have all (i) (xi : r x i) : r i e := by
    rcases cover_three f.three (mem_firstNeighbors.mpr xc) (mem_firstNeighbors.mpr xa)
        (mem_firstNeighbors.mpr xb) ca cb (different f.oriented ab) (mem_firstNeighbors.mpr xi)
        with rfl|rfl|rfl <;> assumption
  exact f.free ⟨d,a,e,da,ae,f.uniform hd he de all⟩

end
end Triangle.Strict
