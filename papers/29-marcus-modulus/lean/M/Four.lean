module
public import M.Lieb
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset Complex
open scoped ComplexConjugate

theorem bool_perm (A : Matrix Bool Bool ℂ) :
    A.permanent = A false false*A true true + A false true*A true false := by
  have hne : (1 : Perm Bool) ≠ swap false true := by
    intro e; have := Equiv.congr_fun e false; simp at this
  have hu : (univ : Finset (Perm Bool)) = {1,swap false true} := by
    symm
    apply eq_univ_of_card
    simp [hne,Fintype.card_perm]
  simp [permanent,hu,hne]
  ring

theorem peel {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    A.permanent = ∑ i, A i 0 * (A.submatrix (fun k : Fin n => swap 0 i k.succ) Fin.succ).permanent := by
  unfold permanent
  rw [←Equiv.sum_comp Perm.decomposeFin.symm (fun σ => ∏ i, A (σ i) i),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,submatrix_apply]

def four (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,a,b; 0,1,c,d; conj a,conj c,1,0; conj b,conj d,0,1]

theorem four_eq (a b c d : ℂ) :
    (four a b c d).permanent =
    1 + a*conj a + b*conj b + c*conj c + d*conj d + (a*d+b*c)*conj (a*d+b*c) := by
  rw [peel]
  norm_num [Fin.sum_univ_succ,peel,permanent_isEmpty,submatrix_apply,swap_apply_def,
    four,Fin.succ_mk]
  ring

theorem four_re (a b c d : ℂ) :
    (four a b c d).permanent.re =
    1 + ‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2 + ‖a*d+b*c‖^2 := by
  rw [four_eq]
  simp only [Complex.mul_conj,add_re,one_re,ofReal_re,normSq_eq_norm_sq]

theorem four_lower (a b c d : ℂ) :
    (1+‖a*d+b*c‖)^2 ≤ (four a b c d).permanent.re := by
  have h := norm_add_le (a*d) (b*c)
  rw [norm_mul,norm_mul] at h
  rw [four_re]
  nlinarith [sq_nonneg (‖a‖-‖d‖),sq_nonneg (‖b‖-‖c‖)]

end Modulus
