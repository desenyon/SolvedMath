module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv
variable {I J : Type} [Fintype I] [Fintype J]

def mean (f : I → ℝ) := (∑ i, f i) / Fintype.card I

theorem mean_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_const [Nonempty I] (x : ℝ) : mean (fun _ : I => x) = x := by
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mean_sum (f : I → J → ℝ) :
    mean (fun i => ∑ j, f i j) = ∑ j, mean fun i => f i j := by
  simp only [mean,←sum_div]
  rw [sum_comm]

theorem mean_comm (f : I → J → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean fun i => f i j) := by
  simp only [mean,←sum_div]
  rw [sum_comm, div_right_comm]

theorem mean_add (f g : I → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  rw [mean,sum_add_distrib,add_div]; rfl

theorem mean_sub (f g : I → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  rw [mean,sum_sub_distrib,sub_div]; rfl

theorem mean_mul (a : ℝ) (f : I → ℝ) :
    mean (fun i => a * f i) = a * mean f := by
  rw [mean,←mul_sum,mul_div_assoc]; rfl

theorem mean_mul' (f : I → ℝ) (a : ℝ) :
    mean (fun i => f i * a) = mean f * a := by
  rw [mean,←sum_mul,mul_div_right_comm]; rfl

theorem mean_perm (e : Perm I) (f : I → ℝ) :
    mean (fun i => f (e i)) = mean f := by rw [mean,Equiv.sum_comp e f]; rfl

variable [DecidableEq I]

theorem mean_order (e : Perm I) (f : Perm I → ℝ) :
    mean (fun π => f (π * e)) = mean f :=
  mean_perm (Equiv.mulRight e) f

end Modulus
