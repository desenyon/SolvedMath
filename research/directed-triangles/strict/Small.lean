import Classify

/-! The irregular seven-vertex quotient fails the triple test on
c,e,f. The nested quotient contains a proper homogeneous set. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Shape
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {a b c d e f g : V}

theorem irregular (k : Shape r T) (l : Names T a b c d e f g)
    (ab : r a b) (ac : r a c) (bc : r b c) (_bd : r b d)
    (cd : r c d) (cg : r c g) (de : r d e) (ea : r e a) (eg : r e g)
    (fa : r f a) (fb : r f b) (fd : r f d) (gf : r g f) : False := by
  have anti (x y : V) (h : r x y) : ¬r y x := k.hr.asymmetric h
  have loop (x : V) : ¬r x x := k.hr.loopless x
  have tri (x y z : V) (h : r x y) (j : r y z) : ¬r z x :=
    fun m => k.ht ⟨x,y,z,h,j,m⟩
  have none (i : V) (hi : i = c ∨ i = e ∨ i = f) : ¬r i c ∧ ¬r i e ∧ ¬r i f := by
    grind only
  obtain ⟨u,h⟩ := k.certificate.shared none
  have := (l u).mp (by rw [k.all]; exact mem_univ u)
  grind only

theorem nested (k : Shape r T) (l : Names T a b c d e f g)
    (_ab : r a b) (ac : r a c) (bc : r b c) (_bd : r b d)
    (cg : r c g) (dc : r d c) (_de : r d e) (_ea : r e a) (ec : r e c)
    (_fa : r f a) (_fb : r f b) (_fd : r f d) (fe : r f e) (gf : r g f) : False := by
  classical
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := l.all
  let D : Finset V := {a,b,d,e}
  have hs : D ⊆ T := insert_subset ha (insert_subset hb
    (insert_subset hd (singleton_subset_iff.mpr he)))
  have h2 : 2 ≤ D.card := by
    have hx : ({a,b} : Finset V) ⊆ D := by simp [D]
    have := card_le_card hx
    simpa [different k.hr _ab] using this
  have anti (x y : V) (h : r x y) : ¬r y x := k.hr.asymmetric h
  have tri (x y z : V) (h : r x y) (j : r y z) : ¬r z x :=
    fun m => k.ht ⟨x,y,z,h,j,m⟩
  have all (x) (hx : x ∈ D) : r f x ∧ r x c := by
    simp only [D,mem_insert,mem_singleton] at hx
    grind only
  have hm : Homogeneous r T D := by
    intro x hx y hy z hz hzo
    obtain ⟨fx,xc⟩ := all x hx
    obtain ⟨fy,yc⟩ := all y hy
    have hcase := (l z).mp hz
    simp only [D,mem_insert,mem_singleton] at hzo
    grind only
  exact k.hr.loopless c (all c (k.prime D hs h2 hm hc)).2

end
end Triangle.Strict.Shape
