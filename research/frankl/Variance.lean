import Tensor

/-! An integer second-moment estimate for products. Independent centered
columns have vanishing mixed moments. No probability library is needed. -/
open Finset
namespace Frankl
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (w : X → ℕ) (c : X → ℤ)

/-- Arbitrary products of test functions factor exactly. -/
theorem factor (g : I → X → ℤ) :
    (∑ u : I → X, (volume w u : ℤ) * ∏ i, g i (u i)) =
    ∏ i, ∑ a, (w a : ℤ) * g i a := by
  rw [Fintype.prod_sum (κ := fun _ : I => X) (fun i a => (w a : ℤ)*g i a)]
  simp only [volume,Nat.cast_prod,prod_mul_distrib]

def spike (i : I) (a : X → ℤ) (k : I) (x : X) : ℤ := if k = i then a x else 1

omit [Fintype X] in
theorem spike_prod (i : I) (u : I → X) :
    (∏ k, spike i c k (u k)) = c (u i) := by
  unfold spike
  rw [prod_ite_eq' univ i (fun k => c (u k)),ite_eq_left (mem_univ _)]

theorem zero_mean (e : ∑ a, (w a : ℤ)*c a = 0) (i : I) :
    ∑ u : I → X, (volume w u : ℤ)*c (u i) = 0 := by
  have b := factor w (spike i c)
  simp only [spike_prod] at b
  rw [b]
  apply prod_eq_zero (mem_univ i)
  simp [spike,e]

theorem off_diag (e : ∑ a, (w a : ℤ)*c a = 0) {i j : I} (h : i ≠ j) :
    ∑ u : I → X, (volume w u : ℤ)*(c (u i)*c (u j)) = 0 := by
  have b := factor w (fun k a => spike i c k a * spike j c k a)
  simp only [prod_mul_distrib,spike_prod] at b
  rw [b]
  apply prod_eq_zero (mem_univ i)
  simp [spike,h,e]

def total (w : X → ℕ) : ℤ := ∑ a, (w a : ℤ)
def bias (w : X → ℕ) (d : X → ℤ) : ℤ := ∑ a, (w a : ℤ) * d a
def center (w : X → ℕ) (d : X → ℤ) (a : X) : ℤ := total w * d a - bias w d

theorem centered (d : X → ℤ) : ∑ a, (w a : ℤ)*center w d a = 0 := by
  simp only [center,mul_sub,mul_left_comm (w _ : ℤ) (total w),sum_sub_distrib,← mul_sum,
    ← sum_mul]
  change total w * bias w d - total w * bias w d = 0
  exact sub_self _

theorem diagonal (d : X → ℤ) (hd : ∀ a, d a ^ 2 = 1) (i : I) :
    (∑ u : I → X, (volume w u : ℤ)*(center w d (u i)*center w d (u i))) =
    (total w ^ 2 - bias w d ^ 2) * ∑ u : I → X, (volume w u : ℤ) := by
  have eq (u : I → X) :
      (volume w u : ℤ)*(center w d (u i)*center w d (u i)) =
      (total w ^ 2 - bias w d ^ 2) * (volume w u : ℤ) -
      (2 * bias w d) * ((volume w u : ℤ)*center w d (u i)) := by
    unfold center
    rw [show total w ^ 2 - bias w d ^ 2 = total w ^ 2 * d (u i) ^ 2 - bias w d ^ 2 by rw [hd, mul_one]]
    ring
  simp only [eq,sum_sub_distrib,← mul_sum,zero_mean w _ (centered w d) i,mul_zero,sub_zero]

theorem variance (d : X → ℤ) (hd : ∀ a, d a ^ 2 = 1) :
    (∑ u : I → X, (volume w u : ℤ) * (∑ i, center w d (u i)) ^ 2) =
    (Fintype.card I : ℤ) * ((total w ^ 2 - bias w d ^ 2) *
      ∑ u : I → X, (volume w u : ℤ)) := by
  let term (i j : I) (u : I → X) :=
    (volume w u : ℤ) * (center w d (u i) * center w d (u j))
  have b (u : I → X) : (volume w u : ℤ) * (∑ i, center w d (u i)) ^ 2 =
      ∑ i, ∑ j, term i j u := by
    rw [sq,sum_mul_sum]
    simp only [mul_sum,term]
  simp only [b]
  rw [sum_comm]
  let D := (total w ^ 2 - bias w d ^ 2) * ∑ u : I → X, (volume w u : ℤ)
  have C : (∑ _i : I, D) = (Fintype.card I : ℤ)*D := by simp
  rw [← C]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · exact diagonal w d hd i
  · intro j _ h
    exact off_diag w _ (centered w d) h.symm
  · exact fun h => False.elim (h (mem_univ i))
end Frankl
