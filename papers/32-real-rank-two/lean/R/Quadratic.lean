module
public import R.Sharp
public import R.Certificates
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Plane
open Finset
abbrev K := ℕ → ℕ → ℝ
def qform (s : Finset ℕ) (A : K) (x : ℕ → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, A i j * x i * x j

theorem qadd (s : Finset ℕ) (A B : K) (x : ℕ → ℝ) :
    qform s (fun i j => A i j + B i j) x = qform s A x + qform s B x := by
  simp only [qform,add_mul,sum_add_distrib]

theorem qscale (s : Finset ℕ) (A : K) (x : ℕ → ℝ) (r : ℝ) :
    qform s (fun i j => r * A i j) x = r * qform s A x := by
  simp only [qform,mul_assoc,mul_sum]

theorem qsq (s : Finset ℕ) (a x : ℕ → ℝ) :
    0 ≤ qform s (fun i j => a i * a j) x := by
  have e : qform s (fun i j => a i * a j) x = (∑ i ∈ s, a i * x i)^2 := by
    rw [qform,sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact sq_nonneg _

theorem pair_lb (a x y : ℝ) : -|a| *(x^2+y^2) ≤ 2*(a*x*y) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x-y))]

theorem sum_symm (s : Finset ℕ) (A : K) (h : ∀ i j, A i j = A j i) (x : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, A i j * (x i ^ 2 + x j ^ 2)) =
      2 * ∑ i ∈ s, (∑ j ∈ s, A i j) * x i ^ 2 := by
  simp only [mul_add,sum_add_distrib,sum_mul,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]

theorem qdd (s : Finset ℕ) (A : K) (h : ∀ i j, A i j = A j i)
    (hd : ∀ i ∈ s, ∑ j ∈ s, |A i j| ≤ 2*A i i) (x : ℕ → ℝ) :
    0 ≤ qform s A x := by
  have e : (∑ i ∈ s, ∑ j ∈ s, ((if i = j then 4*A i i*x i^2 else 0) -
          |A i j| *(x i^2+x j^2))) ≤ 2*qform s A x := by
    rw [qform,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · subst j
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (A i i)) (sq_nonneg (x i))]
    · linarith [pair_lb (A i j) (x i) (x j)]
  simp only [sum_sub_distrib,sum_ite_eq] at e
  rw [sum_symm s (fun i j => |A i j|) (by intro i j; rw [h i j]) x,mul_sum,←sum_sub_distrib] at e
  have m := le_trans (sum_nonneg (fun i hi => by
    simp only [hi,ite_true]
    nlinarith [mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg (x i))])) e
  linarith

end Plane
