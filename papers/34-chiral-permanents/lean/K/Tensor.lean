module
public import K.Seed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Orbit
open Matrix Equiv Finset
open scoped Kronecker ComplexOrder
variable {m n : ℕ}

theorem reindex {I J R : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [CommSemiring R] (e : I ≃ J) (A : Matrix I I R) (B : Matrix J J R)
    (h : ∀ i j, A i j = B (e i) (e j)) : A.permanent = B.permanent := by
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => Fintype.prod_equiv e _ _ fun i => ?_
  rw [h,Equiv.permCongr_apply,e.symm_apply_apply]

def tensors (l r : Rows m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ∑ d, val (l i d) * star (val (r j d))

def gm (l : Rows m) := tensors l l

theorem gm_psd (l : Rows m) : (gm l).PosSemidef := by
  let L : Matrix (Fin m) (Fin 2) ℂ := Matrix.of fun i j => val (l i j)
  have e : gm l = L * Lᴴ := by
    ext i j
    simp only [L,gm,tensors,of_apply,mul_apply,conjTranspose_apply]
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

theorem tensor_cross (l r : Rows 3) (y : Rows n) :
    (tensors l r ⊗ₖ gm y).permanent =
     (paired (fun i => look true (data l r y i)) (fun i => look false (data l r y i))).permanent := by
  apply reindex finProdFinEquiv
  intro i j
  simp only [paired,look,data,side,Bool.false_eq_true,↓reduceIte,finProdFinEquiv.symm_apply_apply,
    val_bar,of_apply,basis,val_times,star_mul,kroneckerMap_apply,tensors,gm]
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=2) (n:=2)),Fintype.sum_prod_type,
    Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [Equiv.symm_apply_apply]
  ring

theorem from_report (l r : Rows 3) (y : Rows n) (g : G)
    (h : report l r y = (true,g)) :
    (tensors l r ⊗ₖ gm y).permanent = val g := by
  rw [tensor_cross]
  exact result_per _ _ h
end Orbit
