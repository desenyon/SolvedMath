module
public import N.Sets
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Lift
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I]

def weight (U : I → Set A) (c : I → ℝ) (S : Set A) : ℝ :=
  ∑ i, if U i = S then c i else 0

theorem total (U : I → Set A) (c : I → ℝ) :
    ∑ S, weight U c S = ∑ i, c i := by
  unfold weight
  rw [Finset.sum_comm]
  simp

theorem count (U : I → Set A) (c : I → ℝ) (x : A) :
    (∑ S, if x ∈ S then weight U c S else 0) =
      ∑ i, if x ∈ U i then c i else 0 := by
  unfold weight
  have h (S : Set A) (g : I → ℝ) : (if x ∈ S then ∑ i, g i else 0) =
      ∑ i, if x ∈ S then g i else 0 := by by_cases a : x ∈ S <;> simp [a]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (U i)]
  · simp
  · intro S _ ne
    simp [Ne.symm ne]
  simp

omit [Fintype A] in
theorem supported (U : I → Set A) (c : I → ℝ) (S : Set A)
    (h : weight U c S ≠ 0) : ∃ i, U i = S := by
  by_contra! a
  simp [weight,a] at h

def valid (M N : Matroid A) (w : Set A → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → M.Indep S ∧ N.Indep S) ∧
  ∀ x, 1 ≤ ∑ S, if x ∈ S then w S else 0

theorem incidence (w : Set A → ℝ) (S : Set A) :
    (∑ x : A, if x ∈ S then w S else 0) = S.ncard * w S := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp

theorem necessary (w : Set E → ℝ) (h : valid (mat false) (mat true) w) :
    13 / 7 ≤ ∑ S, w S := by
  have z : (13 : ℝ) ≤ 7 * ∑ S, w S := by
    calc
      (13 : ℝ) = ∑ _ : E, (1 : ℝ) := by norm_num [E,P,Fintype.card_option]
      _ ≤ ∑ x : E, ∑ S, if x ∈ S then w S else 0 :=
        Finset.sum_le_sum fun x _ => h.2.2 x
      _ = ∑ S, S.ncard * w S := by rw [Finset.sum_comm]; simp_rw [incidence]
      _ ≤ 7 * ∑ S, w S := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases v : w S = 0
        · simp [v]
        apply mul_le_mul_of_nonneg_right _ (h.1 S)
        exact_mod_cast capacity (h.2.1 S v).1
  linarith
