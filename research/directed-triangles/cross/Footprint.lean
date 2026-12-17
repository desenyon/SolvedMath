import Missed

/-! Compare the first two levels with the amount missed by sinks. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

theorem Single.side_gap (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    5 * (weight p (incoming r x) - weight p (firstNeighbors r y)) =
      2 * lossU r p a x y + a := by
  have e := h.sides k p
  have u := l.out x
  have v := l.out y
  rw [formula] at u v
  have g := h.out_sum p
  unfold lossU weight at *
  unfold massOut at g
  omega

theorem Single.touched (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    4 * excessL r p a x + lossU r p a x y ≤
      4 * weight p (uncovered r x (firstNeighbors r y)) := by
  obtain ⟨eq,s,z,_⟩ := h.arithmetic k l
  have pos := l.pos
  by_cases e : uncovered r x (firstNeighbors r y) = incoming r x
  · rw [e]
    have := h.side_gap k l
    omega
  have b := (h.second_sets k (Subset.rfl : firstNeighbors r y ⊆ firstNeighbors r y)).1
  have w := h.all_targets k l 2 (by rwa [b])
  rw [b] at w
  norm_num at w
  omega

theorem Single.miss_lower (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    17 * lossU r p a x y + 72*a ≤
      12 * ∑ v ∈ firstNeighbors r y, weight p (absent r x v) := by
  have hp (i) := (l.left i).le
  have cover := missed_twice_sum k hp x y
  have sources := h.hit k l (crossInto r x (firstNeighbors r y)) (filter_subset _ _)
    (fun i ix u yu iu => mem_filter.mpr ⟨mem_incoming.mpr ix,u,mem_firstNeighbors.mpr yu,iu⟩)
  have first := h.touched k l
  obtain ⟨eq,s,_,_⟩ := h.arithmetic k l
  have cost : 3 * weight p (uncovered r x (sinks r y)) ≤ lossU r p a x y := by
    by_cases ne : (sinks r y).Nonempty
    · have sub : sinks r y ⊆ firstNeighbors r y :=
        fun _ e => mem_firstNeighbors.mpr (mem_sinks.mp e).1
      have := weight_mono hp sub
      have := h.sink_budget k l ne
      omega
    rw [not_nonempty_iff_eq_empty.mp ne]
    simpa [weight,uncovered] using s
  omega

end
end Triangle.Strict
