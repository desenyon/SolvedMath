import Spread

/-! Aggregate shortage of indegrees. The bound allows the shortage to
be distributed arbitrarily among the vertices. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {r : V → V → Prop} {d b : ℕ}

def shortage (r : V → V → Prop) (b : ℕ) := ∑ v, (b - (incoming r v).card)

theorem shortage_bound (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hd : 0 < d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hb : Fintype.card V ≤ 2*d+b) :
    3 * (2*d + b + 1 - Fintype.card V) < shortage r b := by
  let c : ℤ := 2*(d : ℤ) + b + 1 - Fintype.card V
  have hc : 0 < c := by unfold c;omega
  have h := spread hr ht (fun v => hd.trans_le (ho v)) hc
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

theorem triangle_of_shortage (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hs : shortage r d ≤ 3 * (3*d + 1 - Fintype.card V)) : HasTriangle r := by
  by_contra ht
  have hp := d_ge_two hr ht hn ho
  have := shortage_bound (b := d) hr ht (by omega : 0 < d) ho (by omega)
  omega

theorem triangle_of_one_shortage (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    {x : V} (hi : ∀ v, v ≠ x → d ≤ (incoming r v).card)
    (hx : d ≤ (incoming r x).card + 3 * (3*d + 1 - Fintype.card V)) : HasTriangle r := by
  classical
  apply triangle_of_shortage hr hn ho
  unfold shortage
  rw [sum_eq_single x]
  · omega
  · exact fun v _ hv => Nat.sub_eq_zero_of_le (hi v hv)
  simp

theorem Frontier.shortages {W : Type} [Fintype W] [Nonempty W] {s : W → W → Prop} (k : Frontier s d) (ht : ¬HasTriangle s) :
    (∀ b, Fintype.card W ≤ 2*d+b →
      3 * (2*d+b+1-Fintype.card W) < shortage s b) ∧
    (Fintype.card W = 3*d → 4 ≤ shortage s d) ∧
    (Fintype.card W < 3*d → 7 ≤ shortage s d) := by
  have hd := k.degree
  have h := fun b => shortage_bound (b := b) k.oriented ht (by omega : 0 < d)
    (fun u => (k.regular u).ge)
  have hn := k.order
  have := h d (by omega)
  exact ⟨h,by omega,by omega⟩

end
end Triangle
