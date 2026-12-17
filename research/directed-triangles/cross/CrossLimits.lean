import ExcludeSplit

/-! Necessary conditions at arbitrary order. These proofs do not
depend on the solver traces for orders nine and ten. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem Packed.through_eleven (k : Packed r) (small : Fintype.card V ≤ 11) :
    Branches r := by
  intro v u
  by_contra! hn
  obtain ⟨t,ht⟩ := card_pos.mp (k.good.out v)
  have vt := mem_firstNeighbors.mp ht
  have s : Single r v u := fun i => ⟨hn i,fun e => by rw [e,← hn t vt];exact vt⟩
  have := s.twelve k
  omega

structure CrossLimits (r : V → V → Prop) : Prop extends Limits r where
  multi : Fintype.card V ≤ 11 → Branches r
  size : ∀ {x y}, Single r x y → 5 ≤ (firstNeighbors r y).card ∧ 5 ≤ (incoming r x).card
  fork : ∀ {x y}, Single r x y → ∃ u ∈ firstNeighbors r y, 2 ≤ (withinIn r y u).card
  noSplit : ∀ {x y t u v w z}, Single r x y → ¬SplitCycle r y t u v w z
  growth : ∀ {p q : V → ℤ} {a x y n}, Single r x y → Levels r p q a →
    sourcesAt r x y (firstNeighbors r y) n ≠ incoming r x →
    (3^n-2^n) * excessL r p a x ≤ 2^n * weight p (sourcesAt r x y (firstNeighbors r y) n)
  costD : ∀ {p q : V → ℤ} {a x y D}, Single r x y → Levels r p q a →
    D ⊆ firstNeighbors r y → 4*excessL r p a x + lossU r p a x y ≤ charge r p x y D
  internal : ∀ {p q : V → ℤ} {a x y}, Single r x y → Levels r p q a →
    weight p (firstNeighbors r y) <
      ∑ u ∈ firstNeighbors r y, ((withinIn r y u).card : ℤ)*p u

theorem Packed.cross_limits [Nonempty V] (k : Packed r) : CrossLimits r :=
  ⟨k.limits,k.through_eleven,fun h => ⟨h.five_out k,h.five_in k⟩,fun h => h.fork k,
    fun h => h.no_split k,
    fun h l ne => h.all_targets k l _ ne,fun h l sub => h.charged k l sub,
    fun h l => h.more_edges k l⟩

end
end Triangle.Strict
