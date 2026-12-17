import Single

/-! A four-column test and the uniqueness of single-successor arcs. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u v : V}

theorem Reflects.four (f : Reflects r) (S : Finset V) (hs : S.card = 4) :
    ∃ i, ∃ j ∈ S, ∃ l ∈ S, j ≠ l ∧ r i j ∧ r i l := by
  classical
  by_contra! hn
  let w := fun j => if j ∈ S then (-1:ℤ) else 0
  have non (i) : 0 ≤ evalRow r w i := by
    have c : ((firstNeighbors r i).filter (· ∈ S)).card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj l hl
      obtain ⟨e,k⟩ := mem_filter.mp hj
      obtain ⟨d,m⟩ := mem_filter.mp hl
      exact Classical.byContradiction fun ne =>
        hn i j k l m ne (mem_firstNeighbors.mp e) (mem_firstNeighbors.mp d)
    rw [formula]
    have b : (∑ j, w j) = -4 := by
      simp [w,hs]
    rw [b]
    simp only [w,← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one]
    split <;> omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have := f w non i
  simp [w,hi] at this

theorem Packed.unique_single (k : Packed r) (h : Single r x y) (m : Single r u v) : x = u := by
  classical
  by_contra xu
  have f := h.flip k
  have g := m.flip k
  have xy := different k.oriented h.edge
  have uv := different k.oriented m.edge
  have yu : y ≠ u := by rintro rfl;exact h.not_single k v m
  have vx : v ≠ x := by rintro rfl;exact m.not_single k y h
  have yv : y ≠ v := fun e => xu ((g x).mp (show r x v from e ▸ h.edge))
  have iy (i) : r i y ↔ i = x := f i
  have iv (i) : r i v ↔ i = u := g i
  have disj (z) (zx : r z x) (zu : r z u) : False := by
    have zy : ¬r z y := fun e => k.oriented.loopless x ((iy z).mp e ▸ zx)
    have zv : ¬r z v := fun e => k.oriented.loopless u ((iv z).mp e ▸ zu)
    have yz : ¬r y z := fun e => k.free ⟨z,x,y,zx,h.edge,e⟩
    have vz : ¬r v z := fun e => k.free ⟨z,u,v,zu,m.edge,e⟩
    have yy := k.oriented.loopless y
    have vv := k.oriented.loopless v
    have zz := k.oriented.loopless z
    have nyv := mt (iv y).mp yu
    have nvy := mt (iy v).mp vx
    obtain ⟨i,t⟩ := k.reflects.shared (x := y) (y := v) (z := z) (by
      rintro i (rfl|rfl|rfl) <;> exact ⟨by assumption,by assumption,by assumption⟩)
    rw [iy,iv] at t
    rcases t with ⟨e,d⟩|⟨e,d⟩|⟨e,d⟩
    · exact xu (e.symm.trans d)
    · subst i;exact k.oriented.asymmetric zx d
    · subst i;exact k.oriented.asymmetric zu d
  have size : ({x,y,u,v} : Finset V).card = 4 := by
    simp [xy,xu,vx.symm,yu,yv,uv]
  obtain ⟨i,j,hj,l,hl,ne,ij,il⟩ := k.reflects.four _ size
  have ny : ¬r i y := by
    intro e
    have := (iy i).mp e
    subst i
    exact ne (((h j).mp ij).trans ((h l).mp il).symm)
  have nv : ¬r i v := by
    intro e
    have := (iv i).mp e
    subst i
    exact ne (((m j).mp ij).trans ((m l).mp il).symm)
  simp only [mem_insert,mem_singleton] at hj hl
  have d := disj i
  grind only

end
end Triangle.Strict
