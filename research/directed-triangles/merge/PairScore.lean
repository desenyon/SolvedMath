import PairMass

/-! Compare a pair of successors with the score at their parent.
An internal sink is a successor with no edge to another successor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y z : V}
  {p q : V → ℤ} {a : ℤ}

def localUnion (r : V → V → Prop) (x y z : V) := localOut r x y ∪ localOut r x z

theorem Least.pair_neutral (k : Least r) (l : Levels r p q a)
    (xy : r x y) (xz : r x z) (ne : y ≠ z) :
    (∑ i, p i) + 2*a ≤ 3*(weight p (neutral r x) + weight p (localUnion r x y z)) := by
  have sub : firstNeighbors r y ∪ firstNeighbors r z ⊆ neutral r x ∪ localUnion r x y z := by
    intro i hi
    rcases mem_union.mp hi with m|m
    · have yi := mem_firstNeighbors.mp m
      rcases two_steps k.oriented k.free xy yi with e|e
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_localOut.mpr ⟨yi,e⟩))))
      exact mem_union.mpr (.inl e)
    have zi := mem_firstNeighbors.mp m
    rcases two_steps k.oriented k.free xz zi with e|e
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_localOut.mpr ⟨zi,e⟩))))
    exact mem_union.mpr (.inl e)
  have hp (i) := (l.left i).le
  have t := (weight_mono hp sub).trans (weight_union hp _ _)
  have := k.pair_union l ne
  omega

theorem Least.pair_score (k : Least r) (l : Levels r p q a)
    (xy : r x y) (xz : r x z) (ne : y ≠ z) :
    3*score r x p + a + p x ≤ 3*weight p (localUnion r x y z) := by
  have e := k.pair_neutral l xy xz ne
  have d := l.out x
  rw [formula] at d
  unfold score weight at *
  omega

theorem Least.pair_spread (k : Least r) (l : Levels r p q a)
    (xy : r x y) (xz : r x z) (ne : y ≠ z) :
    4*a + max (p x) (q x) + |p x - q x| ≤
      3*dist p q + 3*weight p (localUnion r x y z) := by
  have e := k.pair_score l xy xz ne
  have d := l.estimate k.oriented x x
  simp only [price,missed.mpr (k.oriented.loopless x),ite_true,rise] at d
  rw [abs_eq_max_neg]
  omega

theorem Least.two_sinks (k : Least r) (l : Levels r p q a)
    (ys : y ∈ sinks r x) (zs : z ∈ sinks r x) (ne : y ≠ z) :
    4*a + max (p x) (q x) + |p x - q x| ≤ 3*dist p q ∧ 3*a ≤ 2*dist p q := by
  have empty {i} (hi : i ∈ sinks r x) : localOut r x i = ∅ := by
    exact eq_empty_of_forall_notMem fun j hj => (mem_sinks.mp hi).2
      ⟨j,(mem_localOut.mp hj).symm⟩
  have d := k.pair_spread l (mem_sinks.mp ys).1 (mem_sinks.mp zs).1 ne
  simp only [localUnion,empty ys,empty zs,union_empty,weight,sum_empty,mul_zero,add_zero] at d
  refine ⟨d,?_⟩
  have := k.reflects.half k.oriented l x
  have e := abs_nonneg (p x - q x)
  omega

theorem Least.few_sinks (k : Least r) (l : Levels r p q a) (low : 2*dist p q < 3*a) (x : V) :
    (sinks r x).card ≤ 1 ∧ (sinks (rev r) x).card ≤ 1 := by
  constructor
  · by_contra! h
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
    exact low.not_ge (k.two_sinks l hi hj ne).2
  by_contra! h
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
  have := (k.reverse.two_sinks l.reverse hi hj ne).2
  rw [l.symmetric] at this
  omega

end
end Triangle.Strict
