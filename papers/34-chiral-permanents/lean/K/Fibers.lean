module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Complex.Basic

@[expose] public section
noncomputable section
namespace Orbit
open Equiv Finset

variable {K D : Type}

def fiberMatch (x y : K → D) :
    {σ : Perm K // y = x ∘ σ} ≃ ((d : D) → ({i // y i = d} ≃ {i // x i = d})) where
  toFun σ d := subtypeEquiv σ.val (fun a => by rw [congrFun σ.property a]; rfl)
  invFun p := ⟨(sigmaFiberEquiv y).symm.trans
    ((sigmaCongrRight p).trans (sigmaFiberEquiv x)), by
      funext i
      exact (p (y i) ⟨i,rfl⟩).property.symm⟩
  left_inv σ := by apply Subtype.ext; ext i; rfl
  right_inv p := by
    funext d
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

theorem equiv_number (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Fintype.card (I ≃ J) = if Fintype.card I = Fintype.card J then
      (Fintype.card I).factorial else 0 := by
  split
  next h => exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  next h => exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (Fintype.card_congr e)⟩

theorem match_card (x y : K → D) :
    (Fintype.card {σ : Perm K // y = x ∘ σ} : ℂ) =
      ∏ d, if Fintype.card {i // y i = d} = Fintype.card {i // x i = d} then
        ((Fintype.card {i // y i = d}).factorial:ℂ) else 0 := by
  rw [Fintype.card_congr (fiberMatch x y),Fintype.card_pi,Nat.cast_prod]
  apply prod_congr rfl
  intro d _
  rw [equiv_number]
  split <;> simp

theorem sum_matches (x : K → D) (F : (K → D) → ℂ) :
    (∑ y, (Fintype.card {σ : Perm K // y = x ∘ σ}:ℂ) * F y) =
      ∑ σ : Perm K, F (x ∘ σ) := by
  symm
  rw [← Fintype.sum_fiberwise (fun σ : Perm K => x ∘ σ) (fun σ => F (x ∘ σ))]
  apply sum_congr rfl
  intro y _
  have he (σ : {σ : Perm K // x ∘ σ = y}) : F (x ∘ σ.val) = F y := congrArg F σ.property
  simp only [sum_congr rfl (fun σ _ => he σ),sum_const,card_univ,nsmul_eq_mul]
  rw [Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (Perm K))
    (p:=fun σ : Perm K => x ∘ σ = y) (q:=fun σ : Perm K => y = x ∘ σ) (fun _ => eq_comm))]

end Orbit
