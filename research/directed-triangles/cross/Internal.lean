import Footprint

/-! The internal incoming degrees, weighted by p, have average
strictly greater than one. This holds at every order. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

def withinIn (r : V → V → Prop) (y u : V) := (firstNeighbors r y).filter fun v => r v u

theorem local_sum (p : V → ℤ) (r : V → V → Prop) (y : V) :
    (∑ v ∈ firstNeighbors r y, weight p (localOut r y v)) =
      ∑ u ∈ firstNeighbors r y, ((withinIn r y u).card : ℤ)*p u := by
  have e (v) : localOut r y v = (firstNeighbors r y).filter (r v) := by ext; simp [and_comm]
  simp only [e,weight,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← nsmul_eq_mul,← sum_const]
  unfold withinIn
  rw [sum_filter]

theorem Single.internal (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    12 * weight p (firstNeighbors r y) + lossU r p a x y + 72*a +
      4 * (((firstNeighbors r y).card : ℤ) - 4) *
        (weight p (firstNeighbors r y) - lossU r p a x y) ≤
      12 * ∑ u ∈ firstNeighbors r y, ((withinIn r y u).card : ℤ) * p u := by
  have m := h.miss_lower k l
  have b := sum_congr (s₁ := firstNeighbors r y) rfl
    (fun v hv => h.balance k l (mem_firstNeighbors.mp hv))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,local_sum] at b
  change 3*(∑ v ∈ firstNeighbors r y, weight p (absent r x v)) =
    ((firstNeighbors r y).card : ℤ)*(lossU r p a x y - weight p (firstNeighbors r y)) +
      weight p (firstNeighbors r y) + _ at b
  rw [mul_assoc 4,sub_mul,← neg_sub (lossU r p a x y) (weight p (firstNeighbors r y)),
    mul_neg,mul_neg]
  omega

theorem Single.more_edges (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    weight p (firstNeighbors r y) <
      ∑ u ∈ firstNeighbors r y, ((withinIn r y u).card : ℤ)*p u := by
  have m := h.internal k l
  have := h.four_out k
  obtain ⟨eq,s,z,_⟩ := h.arithmetic k l
  have := l.pos
  have nn := mul_nonneg
    (show 0 ≤ 4*(((firstNeighbors r y).card : ℤ)-4) by omega)
    (show 0 ≤ weight p (firstNeighbors r y)-lossU r p a x y by omega)
  omega

theorem Single.fork (h : Single r x y) (k : Packed r) :
    ∃ u ∈ firstNeighbors r y, 2 ≤ (withinIn r y u).card := by
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  have m := h.more_edges k l
  by_contra! small
  apply (not_le.mpr m)
  apply sum_le_sum
  intro i hi
  have := small i hi
  exact mul_le_of_le_one_left (l.left i).le (by omega)

theorem Single.reverse_fork (h : Single r x y) (k : Packed r) :
    ∃ i ∈ incoming r x, 2 ≤ (withinIn (rev r) x i).card :=
  (h.flip k).fork k.reverse

end
end Triangle.Strict
