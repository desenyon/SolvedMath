import Blend

/-! An explicit positive lower bound for the probability of every
coordinate in one law working for all increasing weights. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ}

def totalGap (r : X → Finset V) (w : X → ℝ) :=
  ∑ x ∈ ground r, variation r w x

structure Everywhere (r : X → Finset V) (p : V → ℝ) : Prop extends Law r p where
  floor : ∀ x ∈ ground r, 1 ≤ 7 * ((ground r).card:ℝ) * p x
  margin : ∀ u, Mass r u →
    ((ground r).card:ℝ) * (3*size u) + totalGap r u ≤
      7 * ((ground r).card:ℝ) * mean (ground r) p (freq r u)

structure Anchored (r : X → Finset V) (x : V) (p : V → ℝ) : Prop extends Law r p where
  atom : 1 ≤ 7 * p x
  safe : ∀ u, Mass r u →
    3*size u + variation r u x ≤ 7*mean (ground r) p (freq r u)

theorem Table.average (b : Table r) (pin : ∀ x ∈ ground r, ∃ p, Anchored r x p) :
    ∃ p, Everywhere r p := by
  have ex (x : V) : ∃ p, x ∈ ground r → Anchored r x p := by
    by_cases hx : x ∈ ground r
    · obtain ⟨p,g⟩ := pin x hx
      exact ⟨p,fun _ => g⟩
    exact ⟨fun _ => 0,fun h => False.elim (hx h)⟩
  choose p hp using ex
  let n : ℝ := (ground r).card
  have pn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr b.has_ground)
  let a (y : V) := n⁻¹ * ∑ x ∈ ground r, p x y
  have e (f : V → ℝ) : n * mean (ground r) a f =
      ∑ x ∈ ground r, mean (ground r) (p x) f := by
    unfold mean a
    rw [mul_sum,sum_comm (s := ground r) (t := ground r)
      (f := fun x y => p x y * f y)]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,mul_inv_cancel_left₀ pn.ne',sum_mul]
  refine ⟨a,⟨?_,?_⟩,?_,?_⟩
  · intro i
    exact mul_nonneg (inv_nonneg.mpr pn.le) (sum_nonneg fun j hj => (hp j hj).pos i)
  · have t := e (fun _ => 1)
    simp only [mean,mul_one] at t
    have h : (∑ x ∈ ground r, ∑ i ∈ ground r, p x i) = n := by
      change _ = ((ground r).card:ℝ)
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (sum_congr (s₁ := ground r) (s₂ := ground r) rfl
          (fun x hx => (hp x hx).norm))
    rw [h] at t
    exact mul_left_cancel₀ pn.ne' (t.trans (mul_one n).symm)
  · intro x hx
    change 1 ≤ 7 * n * (n⁻¹ * _)
    rw [mul_assoc,mul_inv_cancel_left₀ pn.ne']
    refine (hp x hx).atom.trans ?_
    exact mul_le_mul_of_nonneg_left (single_le_sum (s := ground r) (f := fun y => p y x)
      (fun y hy => (hp y hy).pos x) hx) (by norm_num)
  intro u h
  change n * (3 * size u) + totalGap r u ≤ 7 * n * _
  rw [mul_assoc (7:ℝ),e,mul_sum]
  have d := sum_le_sum (s := ground r) (fun x hx => (hp x hx).safe u h)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at d
  exact d

theorem Least.everywhere (b : Least r w) : ∃ p, Everywhere r p := by
  apply b.table.average
  intro x hx
  obtain ⟨p,g⟩ := b.pinned hx
  exact ⟨p,g.toLaw,g.at_pivot.ge,g.safe⟩
end
end Frankl
