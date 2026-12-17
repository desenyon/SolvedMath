import Minimum

/-! Improved numerical bounds via the minimum-mass assignment. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {c : ℤ}

section
variable [DecidableEq V]

theorem seven_exact [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ v, 0 < (firstNeighbors r v).card) (hc : 0 < c) :
    7*c ≤ 2 * ∑ v, max 0 (c + excess r v) := by
  obtain ⟨T,hn,q,h,_,cap⟩ := capped_expansion hr ht ho
  obtain ⟨x,hx,hm⟩ := exists_max_image T q hn
  let f := fun v => max 0 (c + excess r v)
  have he : c * (∑ u ∈ T, q u) ≤ ∑ u ∈ T, q x * f u := by
    calc
      _ ≤ c * (∑ u ∈ T, q u) + ∑ u ∈ T, q u * excess r u :=
        le_add_of_nonneg_right (h.total_excess hr)
      _ = ∑ u ∈ T, q u * (c + excess r u) := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.pos u hu).le).trans
          (mul_le_mul_of_nonneg_right (hm u hu) (le_max_left _ _))
  have hh : ∑ u ∈ T, f u ≤ ∑ u, f u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _
  rw [← mul_sum] at he
  apply le_of_mul_le_mul_left _ (h.pos x hx)
  calc
    _ = c * (7*q x) := by ring
    _ ≤ c * (2 * ∑ u ∈ T, q u) := mul_le_mul_of_nonneg_left (cap x hx) hc.le
    _ = 2 * (c * ∑ u ∈ T, q u) := by ring
    _ ≤ 2 * (q x * ∑ u, f u) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left hh (h.pos x hx).le)) (by decide)
    _ = _ := by unfold f;ring

end

theorem seven_spread [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ v, 0 < (firstNeighbors r v).card) (hc : 0 < c) :
    7*c ≤ 2 * ∑ v, spreadCost r c v := by
  classical
  refine (seven_exact hr ht ho hc).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun v _ => ?_) (by decide))
  unfold excess spreadCost margin
  have := second_bound hr ht v
  omega

variable [Nonempty V] {d b : ℕ}

theorem seven_shortage (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hd : 0 < d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hb : Fintype.card V ≤ 2*d+b) :
    7 * (2*d + b + 1 - Fintype.card V) ≤ 2 * shortage r b := by
  let c : ℤ := 2*(d : ℤ) + b + 1 - Fintype.card V
  have hc : 0 < c := by unfold c;omega
  have h := seven_spread hr ht (fun v => hd.trans_le (ho v)) hc
  have k : (∑ v, spreadCost r c v) ≤ (shortage r b : ℤ) := by
    unfold shortage
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro v _
    unfold spreadCost margin c
    have := partition hr v
    have := ho v
    omega
  unfold c at *
  omega

theorem seven_triangle_of_shortage (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hs : 2 * shortage r d < 7 * (3*d + 1 - Fintype.card V)) : HasTriangle r := by
  by_contra ht
  have hp := d_ge_two hr ht hn ho
  have := seven_shortage (b := d) hr ht (by omega : 0 < d) ho (by omega)
  omega

theorem seven_triangle_of_one_shortage (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    {x : V} (hi : ∀ v, v ≠ x → d ≤ (incoming r v).card)
    (hx : 2*d < 2*(incoming r x).card + 7 * (3*d + 1 - Fintype.card V)) : HasTriangle r := by
  classical
  apply seven_triangle_of_shortage hr hn ho
  unfold shortage
  rw [sum_eq_single x]
  · omega
  · exact fun v _ hv => Nat.sub_eq_zero_of_le (hi v hv)
  simp

theorem Frontier.strong_shortages {W : Type} [Fintype W] [Nonempty W] {s : W → W → Prop} (k : Frontier s d) (ht : ¬HasTriangle s) :
    (∀ b, Fintype.card W ≤ 2*d+b →
      7 * (2*d+b+1-Fintype.card W) ≤ 2 * shortage s b) ∧
    (Fintype.card W = 3*d → 4 ≤ shortage s d) ∧
    (Fintype.card W < 3*d → 7 ≤ shortage s d) := by
  have hd := k.degree
  have h := fun b => seven_shortage (b := b) k.oriented ht (by omega : 0 < d)
    (fun u => (k.regular u).ge)
  have hn := k.order
  have := h d (by omega)
  exact ⟨h,by omega,by omega⟩

end
end Triangle
