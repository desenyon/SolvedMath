import Seven.Names

/-! Two seven-vertex patterns. In the first, a single integer test
has score ten on every row. In the second, two adjacent vertices
have only one successor each in the set. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.SquareCore
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {n : ℕ} {a b c d e f g : V}

theorem irregular (k : SquareCore r n T) (l : Names T a b c d e f g)
    (ab : r a b) (ac : r a c) (bc : r b c) (bd : r b d)
    (cd : r c d) (cg : r c g) (de : r d e) (ea : r e a) (eg : r e g)
    (fa : r f a) (fb : r f b) (fd : r f d) (gf : r g f) : False := by
  let w := atom a (-13) + atom b (-4) + atom c (-18) + atom d (-13) +
    atom e (-22) + atom f (-20) + atom g (-19)
  apply l.no_positive k w <;> simp only [w,score_add,score_atom]
  · rw [entry_diag k.hr a, entry_one.mpr ab, entry_one.mpr ac,
        k.opposite ab bd de ea, entry_rev k.hr ea, entry_rev k.hr fa, k.opposite ac cg gf fa]
    decide
  · rw [entry_rev k.hr ab, entry_diag k.hr b, entry_one.mpr bc,
        entry_one.mpr bd, k.opposite bd de ea ab, entry_rev k.hr fb, k.opposite bc cg gf fb]
    decide
  · rw [entry_rev k.hr ac, entry_rev k.hr bc, entry_diag k.hr c,
        entry_one.mpr cd, k.opposite cd de ea ac, k.opposite cg gf fa ac, entry_one.mpr cg]
    decide
  · rw [k.opposite de ea ab bd, entry_rev k.hr bd, entry_rev k.hr cd,
        entry_diag k.hr d, entry_one.mpr de, entry_rev k.hr fd, k.opposite de eg gf fd]
    decide
  · rw [entry_one.mpr ea, k.opposite ea ab bd de, k.opposite ea ac cd de,
        entry_rev k.hr de, entry_diag k.hr e, k.opposite eg gf fd de, entry_one.mpr eg]
    decide
  · rw [entry_one.mpr fa, entry_one.mpr fb, k.opposite fa ac cg gf,
        entry_one.mpr fd, k.opposite fd de eg gf, entry_diag k.hr f, entry_rev k.hr gf]
    decide
  · rw [k.opposite gf fa ac cg, k.opposite gf fb bc cg, entry_rev k.hr cg,
        k.opposite gf fd de eg, entry_rev k.hr eg, entry_one.mpr gf, entry_diag k.hr g]
    decide

theorem nested (k : SquareCore r n T) (l : Names T a b c d e f g)
    (_ab : r a b) (ac : r a c) (bc : r b c) (_bd : r b d)
    (cg : r c g) (dc : r d c) (_de : r d e) (_ea : r e a) (ec : r e c)
    (_fa : r f a) (_fb : r f b) (_fd : r f d) (fe : r f e) (gf : r g f) : False := by
  obtain ⟨_,_,hc,_,_,hf,hg⟩ := l.all
  have anti (x y : V) (h : r x y) : ¬r y x := k.hr.asymmetric h
  have loop (x : V) : ¬r x x := k.hr.loopless x
  have tri (x y z : V) (h : r x y) (j : r y z) : ¬r z x :=
    fun m => k.ht ⟨x,y,z,h,j,m⟩
  apply k.branch hc hg hf cg gf
  · intro u hu
    have := (l u).mp hu
    grind only
  intro u hu
  have := (l u).mp hu
  grind only

end
end Triangle.SquareCore
