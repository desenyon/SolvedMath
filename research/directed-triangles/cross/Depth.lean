import Targets

/-! Exponential growth up to the first time all of L is reached.
A correction term records the mass of U outside the reverse wave. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

theorem Single.depth (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : D ⊆ firstNeighbors r y) (n : ℕ) (ne : sourcesAt r x y D n ≠ incoming r x) :
    3^n * (excessL r p a x - weight p (firstNeighbors r y \ D)) ≤
      2^n * (excessL r p a x + weight p (sourcesAt r x y D n) -
        weight p (remainingAt r x y D n)) := by
  have start : surplus p a {x} (insert y D) =
      excessL r p a x - weight p (firstNeighbors r y \ D) := by
    have yn : y ∉ D := fun hy => k.oriented.loopless y (mem_firstNeighbors.mp (sub hy))
    have one : weight p {x} = p x := sum_singleton _ _
    have step : weight p (insert y D) = p y + weight p D := sum_insert yn
    have := h.sides k p
    have := weight_diff p sub
    unfold surplus excessL
    omega
  rw [← start,← h.partition_wave k sub p a n]
  exact l.back_wave k.toLeast (insert_nonempty _ _) (h.starts k sub) n (proper_wave n ne k)

theorem Single.all_targets (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (n : ℕ) (ne : sourcesAt r x y (firstNeighbors r y) n ≠ incoming r x) :
    (3^n - 2^n) * excessL r p a x ≤ 2^n * weight p (sourcesAt r x y (firstNeighbors r y) n) := by
  have g := h.depth k l (Subset.rfl : firstNeighbors r y ⊆ firstNeighbors r y) n ne
  have e : remainingAt r x y (firstNeighbors r y) n = ∅ := by
    refine sdiff_eq_empty_iff_subset.mpr ?_
    intro i hi
    exact wave_start (rev r) {x} (insert y (firstNeighbors r y)) n (mem_insert_of_mem hi)
  have z : weight p ∅ = 0 := sum_empty
  have em : firstNeighbors r y \ firstNeighbors r y = ∅ := sdiff_eq_empty_iff_subset.mpr Subset.rfl
  rw [em,z,e,z,sub_zero,sub_zero,mul_add] at g
  rw [sub_mul]
  omega

theorem Single.reaches (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (n : ℕ) (big : 2^n * weight p (incoming r x) ≤ (3^n - 2^n) * excessL r p a x) :
    sourcesAt r x y (firstNeighbors r y) n = incoming r x := by
  by_contra ne
  have lt : weight p (sourcesAt r x y (firstNeighbors r y) n) < weight p (incoming r x) := by
    have sub : sourcesAt r x y (firstNeighbors r y) n ⊆ incoming r x := inter_subset_left
    obtain ⟨v,hv,vn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have m : 0 < weight p (incoming r x \ sourcesAt r x y (firstNeighbors r y) n) :=
      sum_pos (fun i _ => l.left i) ⟨v,mem_sdiff.mpr ⟨hv,vn⟩⟩
    have := weight_diff p sub
    omega
  exact (not_lt.mpr (big.trans (h.all_targets k l n ne)))
    (mul_lt_mul_of_pos_left lt (by positivity))

theorem Single.advance (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : D ⊆ firstNeighbors r y) (n : ℕ) (ne : sourcesAt r x y D (n+1) ≠ incoming r x) :
    excessL r p a x + 3*weight p (sourcesAt r x y D n) + 2*weight p (remainingAt r x y D (n+1)) ≤
      2*weight p (sourcesAt r x y D (n+1)) + 3*weight p (remainingAt r x y D n) := by
  have g := l.back_step k.toLeast
    ((insert_nonempty y D).mono (wave_start (rev r) {x} (insert y D) n))
    (wave_avoids (rev r) (h.starts k sub) (n+1)) (proper_wave (n+1) ne k)
    (wave_step (rev r) {x} (insert y D) n) (by
      intro i j hj ij
      by_cases e : i ∈ ({x} : Finset V)
      · exact .inr e
      left
      rw [wave]
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e,j,hj,ij⟩)))
  change 3 * surplus p a {x} (approaching r x y D n) ≤
    2 * surplus p a {x} (approaching r x y D (n+1)) at g
  rw [h.partition_wave k sub p a n,h.partition_wave k sub p a (n+1)] at g
  omega

end
end Triangle.Strict
