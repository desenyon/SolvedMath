import Neutrals

/-! Uniform consequences of the joint perturbation. The price cap
only matters on coordinates where the reverse weight is larger. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q : V → ℤ} {a : ℤ}

def PriceCap (r : V → V → Prop) (p q : V → ℤ) (K : ℤ) : Prop :=
  3 ≤ K ∧ ∀ j v, p j < q j → j ≠ v → ¬r j v → 1+discount r j v ≤ K

theorem PriceCap.allowed {K : ℤ} (x : PriceCap r p q K) :
    Admissible r p q (rise p q) K := by
  have k := x.1
  refine ⟨by omega,fun j => le_max_left _ _,?_,?_⟩
  · intro j
    have e : 0 ≤ rise p q j := le_max_left _ _
    have := mul_le_mul_of_nonneg_right k e
    omega
  intro j v ne nv
  by_cases h : p j < q j
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (x.2 j v h ne nv) (le_max_left _ _)
  rw [show rise p q j = 0 by unfold rise;omega,zero_mul,mul_zero]

theorem Levels.cap_gap [Nonempty V] (h : Levels r p q a) (k : Least r)
    {K : ℤ} (cap : PriceCap r p q K) :
    K * a ≤ (K-1) * dist p q := by
  have g := cap.1
  have e : dist p q ≤ K * (dist p q - a) := by
    by_cases c : ∀ i, dist p q - a < p i
    · exact h.budget k.oriented k.free k.reflects cap.allowed (by omega) c
    push Not at c
    obtain ⟨i,hi⟩ := c
    have := k.reflects.half k.oriented h i
    have hs := h.separated k.oriented k.free k.reflects
    have ineq := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hs.le)
    omega
  rw [mul_sub] at e
  rw [sub_mul,one_mul]
  omega

theorem Least.order_cap (k : Least r) (hn : 8 ≤ Fintype.card V) (p q : V → ℤ) :
    PriceCap r p q (Fintype.card V - 3) := by
  refine ⟨by omega,?_⟩
  intro j v _ _ _
  have := k.good.out j
  have := k.two_neutrals j
  have part := Triangle.partition k.oriented j
  have h := discount_le r j v
  omega

theorem Levels.order_gap [Nonempty V] (h : Levels r p q a) (k : Least r)
    (hn : 8 ≤ Fintype.card V) :
    ((Fintype.card V : ℤ) - 3)*a ≤ ((Fintype.card V : ℤ) - 4)*dist p q := by
  have b := h.cap_gap k (k.order_cap hn p q)
  rwa [show (Fintype.card V : ℤ) - 3 - 1 = (Fintype.card V : ℤ) - 4 by omega] at b

end
end Triangle.Strict
