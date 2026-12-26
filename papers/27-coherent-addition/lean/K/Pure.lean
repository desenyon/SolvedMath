module
public import K.Support
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
variable {m n : ℕ}

theorem gm_id (n : ℕ) :
    gamma (coeff (LinearMap.id : Sq n →ₗ[ℂ] Sq n)) = n.factorial := by
  have e (σ ρ τ : P n) :
      (∏ a, coeff (LinearMap.id : Sq n →ₗ[ℂ] Sq n) a (σ a) (ρ a) (τ a)) =
      if ρ = 1 ∧ τ = σ then (1:ℂ) else 0 := by
    simp only [coeff,LinearMap.id_apply,single_apply,prod_ite_zero,prod_const_one,mem_univ,true_implies]
    congr 1
    apply propext
    constructor
    · intro h
      exact ⟨Equiv.ext fun i => (h i).1.symm,Equiv.ext fun i => (h i).2.symm⟩
    · rintro ⟨rfl,rfl⟩ i
      exact ⟨rfl,rfl⟩
  have ss (σ : P n) : sgn σ * sgn σ = 1 := by
    have ei : sgn σ⁻¹ = sgn σ := by simp [sgn]
    conv => lhs; lhs; rw [←ei]
    simp [sgn,←Int.cast_mul,←Units.val_mul]
  have s1 : sgn (1 : P n) = 1 := by simp [sgn]
  simp [gamma,e,ite_and,s1,ss,P,Fintype.card_perm]
end Slice
