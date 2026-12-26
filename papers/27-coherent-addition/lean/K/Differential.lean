module
public import QP.Gamma
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
namespace Shift
open QP Finset Equiv
variable {n : ℕ}
def curve (A B : Tensor ℂ n) (z : ℂ) : Tensor ℂ n :=
  fun a b i j => A a b i j + z * B a b i j
def place (T D : Tensor ℂ n) (k : Fin n) : Tensor ℂ n :=
  fun a b i j => if b = k then D a b i j else T a b i j

theorem factor (T D : Tensor ℂ n) (σ ρ τ : P n) (c : Fin n) :
    (∏ a, place T D (σ c) a (σ a) (ρ a) (τ a)) =
    (∏ a ∈ univ.erase c, T a (σ a) (ρ a) (τ a)) * D c (σ c) (ρ c) (τ c) := by
  rw [←prod_erase_mul _ _ (mem_univ c)]
  simp only [place,Equiv.apply_eq_iff_eq,ite_true]
  congr 1
  exact prod_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1

theorem one_column (T D : Tensor ℂ n) (k : Fin n) (x : ℂ) :
    gamma (place T (fun a b i j => x * D a b i j) k) = x * gamma (place T D k) := by
  simp only [gamma,mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => ?_
  have e := factor T D σ ρ τ (σ.symm k)
  have h := factor T (fun a b i j => x * D a b i j) σ ρ τ (σ.symm k)
  rw [Equiv.apply_symm_apply] at e h
  rw [e,h]
  ring

theorem gamma_diff (A B : Tensor ℂ n) (x : ℂ) :
    HasDerivAt (fun z => gamma (curve A B z))
      (∑ k, gamma (place (curve A B x) B k)) x := by
  unfold gamma
  conv => arg 2; rw [sum_comm]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  conv => arg 2; rw [sum_comm]
  refine HasDerivAt.fun_sum fun ρ _ => ?_
  conv => arg 2; rw [sum_comm]
  refine HasDerivAt.fun_sum fun τ _ => ?_
  conv => arg 2; rw [←Equiv.sum_comp σ]
  conv => arg 2; simp only [factor,←mul_sum]
  apply HasDerivAt.const_mul
  conv => arg 2; simp only [←smul_eq_mul]
  refine HasDerivAt.fun_finsetProd (f:=fun a z => curve A B z a (σ a) (ρ a) (τ a))
    (f':=fun a => B a (σ a) (ρ a) (τ a)) ?_
  intro a _
  simpa only [one_mul,curve] using! ((hasDerivAt_id' x).mul_const
    (B a (σ a) (ρ a) (τ a))).const_add (A a (σ a) (ρ a) (τ a))
end Shift
