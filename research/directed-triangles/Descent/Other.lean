import Descent.Patterns

/-! An irregular seven-vertex quotient violates a weighted column
inequality. A nested one contains a proper homogeneous subset. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Skeleton
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {a b c d e f g : V}

theorem irregular (k : Skeleton r T) (l : Names T a b c d e f g)
    (ab : r a b) (ac : r a c) (bc : r b c) (bd : r b d)
    (cd : r c d) (cg : r c g) (de : r d e) (ea : r e a) (eg : r e g)
    (fa : r f a) (fb : r f b) (fd : r f d) (gf : r g f) : False := by
  let w := atom a (-13) + atom b (-4) + atom c (-18) + atom d (-13) +
    atom e (-22) + atom f (-20) + atom g (-19)
  obtain ⟨q,hp,hq⟩ := k.weights
  let price := fun u => ∑ v ∈ T, q v * score r v u
  have add (u v : V → ℤ) : price (u+v) = price u + price v := by
    simp only [price,score_add,mul_add,sum_add_distrib]
  have cost (v) (hv : v ∈ T) (m : ℤ) (hm : m ≤ 0) : price (atom v m) ≤ 0 := by
    have e : price (atom v m) = m * ∑ u ∈ T, q u * entry r u v := by
      unfold price
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [score_atom,mul_left_comm]
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg hm (hq v hv)
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := l.all
  have le : price w ≤ 0 := by
    simp only [w,add]
    exact add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
      (cost a ha _ (by decide)) (cost b hb _ (by decide))) (cost c hc _ (by decide)))
      (cost d hd _ (by decide))) (cost e he _ (by decide))) (cost f hf _ (by decide)))
      (cost g hg _ (by decide))
  refine le.not_gt (sum_pos (fun x hx => mul_pos (hp x hx) ?_) ⟨a,ha⟩)
  rcases (l x).mp hx with hx|hx|hx|hx|hx|hx|hx <;> rw [hx] <;> simp only [w,score_add,score_atom]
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

theorem nested (k : Skeleton r T) (l : Names T a b c d e f g)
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
end Triangle.Skeleton
