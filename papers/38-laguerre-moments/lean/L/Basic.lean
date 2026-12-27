module
public import L.Gram
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace Lag
open Finset Matrix
open scoped Kronecker

def fac (k : ℕ) : ℝ := k.factorial
def bin (n k : ℕ) : ℝ := n.choose k
def ones (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ => 1

def shifted (m : ℕ) (a b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  a • (1 : Matrix (Fin m) (Fin m) ℝ) + b • ones m

def simplex (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i=j then 1 else -(1/((m:ℝ)-1))

def pate {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :=
  (ones k ⊗ₖ M).permanent / fac k ^ m

theorem transpose_factors {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    (ones k ⊗ₖ M).permanent = (M ⊗ₖ ones k).permanent := by
  let e := Equiv.prodComm (Fin k) (Fin m)
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply,ones,kroneckerMap_apply,e]

theorem fp (i : ℕ) : 0 < fac i := by unfold fac; positivity

theorem bin_fac {n k : ℕ} (h : k ≤ n) :
    bin n k * fac k * fac (n-k) = fac n := by
  unfold bin fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem fac_succ (k : ℕ) : fac (k+1) = (k+1:ℝ)*fac k := by
  simp [fac,Nat.factorial_succ]

@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]

end Lag
