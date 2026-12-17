import Boundary

/-! A global second-moment obstruction, including vectors on the
boundary of the feasible cone. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}

theorem Least.incoming_bound (k : Least r) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ v, a ≤ evalRow r p v) (x : V) :
    (∑ i, p i) + 3*evalRow r p x + a + 3*massOut (rev r) p x ≤ 7*massOut r p x := by
  obtain ⟨y,_,b⟩ := k.local_expansion hp x
  have e := triple_score k.oriented x p
  have h := ha y
  rw [formula,formula] at e
  unfold score at e
  rw [formula]
  unfold massOut at *
  omega

theorem Least.moment (k : Least r) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ v, a ≤ evalRow r p v) :
    4*(∑ v, (p v)^2) + 5*(∑ v, p v * evalRow r p v) + 3*(∑ i, p i)*a ≤
      (∑ v, p v)^2 := by
  have l : (∑ v, p v * ((∑ i, p i) + 3*evalRow r p v + a + 3*massOut (rev r) p v)) ≤
      ∑ v, p v * (7*massOut r p v) :=
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (k.incoming_bound hp ha v) (hp v)
  have f : ∑ v, p v * evalRow r p v =
      ∑ v, (3*(p v * massOut r p v) + (p v)^2 - p v*(∑ i, p i)) := by
    exact sum_congr rfl fun v _ => by rw [formula];unfold massOut;ring
  simp only [mul_add,mul_left_comm (p _) (3:ℤ),mul_left_comm (p _) (7:ℤ),
    sum_add_distrib,← sum_mul,← mul_sum] at l
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at f
  have t := weighted_count r p
  rw [sq (∑ v, p v),mul_assoc]
  omega

theorem Levels.concentration (h : Levels r p q a) (k : Least r) :
    4*(∑ v, (p v)^2) + 8*a*(∑ i, p i) ≤ (∑ v, p v)^2 := by
  have b := k.moment (fun i => (h.left i).le) (fun i => (h.out i).ge)
  simp only [h.out,← sum_mul,mul_assoc] at b
  rw [mul_assoc,mul_comm a]
  omega

end
end Triangle.Strict
