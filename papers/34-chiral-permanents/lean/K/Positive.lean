module
public import K.Tensor
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace Orbit
open Matrix MvPolynomial Equiv Finset
open scoped Kronecker ComplexConjugate
variable {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

def conjugate (V : K → J → ℂ) := fun i j => conj (V i j)

theorem coeff_bar (V : K → J → ℂ) (e : J →₀ ℕ) :
    (∏ i, lf (conjugate V i)).coeff e = conj ((∏ i, lf (V i)).coeff e) := by
  rw [expand,expand,coeff_sum,coeff_sum, _root_.map_sum]
  apply sum_congr rfl
  intro x _
  simp only [coeff_monomial,apply_ite (conj : ℂ → ℂ),map_zero,wt,conjugate,map_prod]

omit [DecidableEq K] [DecidableEq J] in
theorem nonzero_prod (V : K → J → ℂ) (h : ∀ i, ∑ j, V i j ≠ 0) :
    (∏ i, lf (V i)) ≠ 0 := by
  intro e
  have t := congrArg (eval (fun _ => (1:ℂ))) e
  simp only [map_prod,lf, _root_.map_sum,eval_monomial,one_pow,Finsupp.prod,Finset.prod_const_one,mul_one,map_zero] at t
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => h i) t

theorem positive (V : K → J → ℂ) (h : ∀ i, ∑ j, V i j ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ (paired V (conjugate V)).permanent = (x : ℂ) := by
  let P := ∏ i, lf (V i)
  refine ⟨∑ e ∈ P.support, (∏ j, ((e j).factorial : ℝ)) * Complex.normSq (P.coeff e),?_,?_⟩
  · apply sum_pos _ (support_nonempty.mpr (nonzero_prod V h))
    intro e he
    exact mul_pos (prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (e j))
      (Complex.normSq_pos.mpr (mem_support_iff.mp he))
  · rw [←permanent_transpose]
    have e : (paired V (conjugate V))ᵀ = paired (conjugate V) V := by
      ext i j; simp [paired,mul_comm]
    rw [e]
    rw [paired_sum (conjugate V) V P.support id (fun e => P.coeff e) P.as_sum,
        Complex.ofReal_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [id_eq,coeff_bar,mul_assoc]
    rw [show P.coeff e * conj ((∏ i, lf (V i)).coeff e) = _ from Complex.mul_conj (P.coeff e)]
    simp [weight]

variable {m n : ℕ}

theorem self_pos (p : Rows m) (q : Rows n)
    (hp : ∀ i, ∑ d, val (p i d) ≠ 0) (hq : ∀ i, ∑ d, val (q i d) ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ (gm p ⊗ₖ gm q).permanent = (x : ℂ) := by
  let V := fun i : Fin m × Fin n => fun j : Fin 2 × Fin 2 =>
      val (p i.1 j.1) * val (q i.2 j.2)
  have h (i : Fin m × Fin n) : ∑ j, V i j ≠ 0 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa only [V,Finset.sum_mul,Finset.mul_sum] using mul_ne_zero (hp i.1) (hq i.2)
  have e : gm p ⊗ₖ gm q = paired V (conjugate V) := by
    ext i j
    simp only [paired,V,gm,tensors,conjugate,kroneckerMap_apply,of_apply,
      Complex.star_def,map_mul,Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    apply sum_congr rfl;intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro b _
    ring
  rw [e]
  exact positive V h
end Orbit
