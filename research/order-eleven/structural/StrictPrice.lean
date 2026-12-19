import DiscountTest

/-!
For a vertex with exactly two predecessors, combine the new discount
bound with the earlier covering and neutral-mass estimates to obtain
a strict inequality. Reversal gives the result for two successors.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V}
  {p q : V → ℤ} {a : ℤ}

theorem Least.indegree_two_strict (k : Least r) (l : Levels r p q a)
    (two : (firstNeighbors (rev r) x).card = 2) :
    a < p x := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have pre (i) : r i x ↔ i = u ∨ i = v := by
    have e : i ∈ firstNeighbors (rev r) x ↔ r i x := mem_firstNeighbors
    rw [←e,eq,mem_insert,mem_singleton]
  let U := firstNeighbors r u ∪ firstNeighbors r v
  let B := univ \ ({u,v} : Finset V)
  let D := B \ U
  have mem (j) : j ∈ D ↔ ¬r j x ∧ ¬r u j ∧ ¬r v j := by
    simp [D,B,U,pre,mem_firstNeighbors]
  have nx : x ∉ D := fun e => ((mem x).mp e).2.1 ((pre u).mpr (.inl rfl))
  have back (j) (hj : j ∈ D) := ((mem j).mp hj).1
  have no (i) (ix : r i x) (j) (hj : j ∈ D) : ¬r i j := by
    rcases (pre i).mp ix with rfl|rfl
    · exact ((mem j).mp hj).2.1
    exact ((mem j).mp hj).2.2
  rcases k.unshared_strict l nx back no with h|bad
  · exact h
  have sub : B \ D ⊆ U := by
    intro j hj
    exact Classical.byContradiction fun hn =>
      (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hn⟩)
  have lo := weight_mono (fun i => (l.left i).le) sub
  have loD : weight p (B \ D) + weight p D = weight p B := weight_diff p (sdiff_subset : D ⊆ B)
  have lo' := weight_diff p (subset_univ ({u,v} : Finset V))
  have hi : weight p (firstNeighbors r u ∪ firstNeighbors r v) +
      weight p (firstNeighbors r u ∩ firstNeighbors r v) =
      weight p (firstNeighbors r u) + weight p (firstNeighbors r v) := sum_union_inter
  have db : ({x} : Finset V) ⊆ firstNeighbors r u ∩ firstNeighbors r v :=
    singleton_subset_iff.mpr (mem_inter.mpr
      ⟨mem_firstNeighbors.mpr ((pre u).mpr (.inl rfl)),
       mem_firstNeighbors.mpr ((pre v).mpr (.inr rfl))⟩)
  have dup := weight_mono (fun i => (l.left i).le) db
  have t := triple_score k.oriented x p
  have z := l.neutral_mass k x
  have b := l.out x
  have c := l.out u
  have d := l.out v
  have f := k.strict_half l x
  have hp := l.pos
  rw [formula,formula,score,eq] at t
  rw [formula] at b c d
  unfold U B at lo
  unfold B at loD
  unfold weight at *
  simp only [sum_insert (show u ∉ ({v} : Finset V) by simpa using ne),sum_singleton] at lo' dup t
  have upper : 9*(p u+p v) ≤ 4*(∑ j, p j)-5*a-7*p x := by omega
  have lower : (∑ j, p j)+3*p x ≤ 2*(p u+p v)+2*a + 3*(∑ j ∈ D, p j) := by omega
  have total : 0 ≤ ∑ j, p j := sum_nonneg fun j _ => (l.left j).le
  omega

theorem Least.outdegree_two_strict (k : Least r) (l : Levels r p q a)
    (two : (firstNeighbors r x).card = 2) :
    a < q x :=
  k.reverse.indegree_two_strict l.reverse two

end
end Triangle.Strict
