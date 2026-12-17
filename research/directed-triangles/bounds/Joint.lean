import Concentration

/-! Superpose predecessor discounts and keep the signed score of
each column. The only resource constraint is pointwise. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}

theorem joint_witness [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (p b : V → ℤ) (m : ℤ) (cost : ∀ i, massOut r b i ≤ m*p i) :
    ∃ v, m * score r v p ≤ ∑ j, b j * discount r j v := by
  classical
  let f := fun j u => ∑ x ∈ incoming r j, atom x (-1) u
  let w := (fun u => m*p u) + ∑ j, fun u => b j * f j u
  have nn (i) : 0 ≤ w i := by
    have t : ∑ j, b j * f j i = -massOut r b i := by
      have e : firstNeighbors r i = univ.filter (r i) := by ext;simp
      rw [massOut,e,sum_filter,← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro j _
      simp only [f,atom,sum_ite_eq',mem_incoming]
      split <;> simp
    simp only [w,Pi.add_apply,Finset.sum_apply,t]
    have := cost i
    omega
  obtain ⟨v,hv⟩ := (ordinary hr ht w nn).witness hr
  unfold w at hv
  rw [score_add,score_scale,score_sum] at hv
  simp only [score_scale,f,score_sum_atoms,mul_neg,sum_neg_distrib] at hv
  exact ⟨v,by unfold discount;omega⟩

/-- Every coordinate can use a different price. At the diagonal only
two thirds of a positive difference remain. -/
def Admissible (r : V → V → Prop) (p q b : V → ℤ) (m : ℤ) : Prop :=
  0 ≤ m ∧ (∀ j, 0 ≤ b j) ∧
    (∀ j, 3*b j ≤ 2*(m*rise p q j)) ∧
    ∀ j v, j ≠ v → ¬r j v → b j * (1 + discount r j v) ≤ m * rise p q j

theorem Admissible.term {b : V → ℤ} {m : ℤ} (u : Admissible r p q b m)
    (hr : IsOriented r) (ht : ¬HasTriangle r) (f : Reflects r) (j v : V) :
    3*b j + 3*(b j*discount r j v) ≤ m*(3*rise p q j - price r j v*(q j-p j)) := by
  by_cases e : r j v
  · have z := mul_nonneg u.1 (gap_nonneg hr j v p q)
    have h := mul_le_mul_of_nonneg_left (discount_out hr ht f e) (u.2.1 j)
    rw [mul_neg_one] at h
    omega
  by_cases he : j = v
  · subst v
    have d := u.2.2.1 j
    have g := mul_le_mul_of_nonneg_left (le_max_right (0:ℤ) (q j - p j)) u.1
    change m*(_ - _) ≤ m * rise p q j at g
    simp only [discount_self hr,mul_zero,price,missed.mpr e,ite_true,add_zero,
      mul_sub m (3 * _),mul_left_comm m 3,zero_add,one_mul]
    omega
  have h := u.2.2.2 j v he e
  rw [mul_add,mul_one] at h
  simp only [price,missed.mpr e,ite_eq_right he,zero_mul,add_zero,sub_zero,
    mul_left_comm m 3,mul_zero]
  omega

theorem Levels.joint [Nonempty V] (h : Levels r p q a) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (f : Reflects r) {b : V → ℤ} {m : ℤ}
    (u : Admissible r p q b m) (cost : ∀ i, massOut r b i ≤ m*p i) :
    (∑ j, b j) ≤ m*(dist p q-a) := by
  obtain ⟨v,hv⟩ := joint_witness hr ht p b m cost
  have s := sum_le_sum (s := univ) (fun j _ => u.term hr ht f j v)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← h.difference hr] at s
  rw [mul_left_comm m 3,mul_sub m,mul_sub m] at s
  rw [mul_sub]
  omega

end
end Triangle.Strict
