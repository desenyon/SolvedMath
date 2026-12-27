module
public import M.Top

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Matrix Modulus
open scoped ComplexConjugate
variable {K : Type} [Fintype K] [DecidableEq K]

def liftA (A : Matrix K K ℝ) := A.map Complex.ofReal

omit [DecidableEq K] in
theorem term_lift (A : Matrix K K ℝ) (σ : Perm K) :
    term (liftA A) σ = Complex.ofReal (term A σ) := by
  simp [term,liftA]

theorem per_lift (A : Matrix K K ℝ) :
    (liftA A).permanent = (A.permanent:ℂ) := by
  simp [permanent,liftA]

theorem lift_gram {A : Matrix K K ℝ} (h : A.PosSemidef) :
    ∃ V : K → K → ℂ, liftA A = gram V := by
  obtain ⟨U,e⟩ := real_factor h
  refine ⟨fun i j => (U j i:ℂ),?_⟩
  ext i j : 1
  rw [e]
  simp [liftA,mul_apply]

theorem cofactor_form (A : Matrix K K ℝ) (f : K → ℝ) :
    f ⬝ᵥ (cofactor A *ᵥ f) = ∑ σ : Perm K, term A σ * ∑ j, f (σ j)*f j := by
  simp only [dotProduct,mulVec,cofactor,of_apply,sum_mul,mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  symm
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (σ j)]
  · simp; ring
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi),zero_mul,mul_zero]
  · simp

theorem form_pair (A : Matrix K K ℝ) (t : K → ℂ) :
    (quad (liftA A) t).re =
      (fun i => (t i).re) ⬝ᵥ (cofactor A *ᵥ fun i => (t i).re) +
      (fun i => (t i).im) ⬝ᵥ (cofactor A *ᵥ fun i => (t i).im) := by
  rw [cofactor_form,cofactor_form,←sum_add_distrib,quad,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [term_lift,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←mul_add,←sum_add_distrib,weight,Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [Complex.mul_re]

theorem form_real (A : Matrix K K ℝ) (f : K → ℝ) :
    (quad (liftA A) (fun i => (f i:ℂ))).re = f ⬝ᵥ (cofactor A *ᵥ f) := by
  rw [form_pair]
  simp [dotProduct]

theorem form_upper {A : Matrix K K ℝ} (h : A.IsHermitian) (t : K → ℂ) :
    (quad (liftA A) t).re ≤ top (cofactor_hermitian h) * size t ^ 2 := by
  rw [form_pair,size_sq]
  have a := top_form (cofactor_hermitian h) (fun i => (t i).re)
  have b := top_form (cofactor_hermitian h) (fun i => (t i).im)
  refine le_trans (add_le_add a b) (le_of_eq ?_)
  rw [←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

end Remainder
