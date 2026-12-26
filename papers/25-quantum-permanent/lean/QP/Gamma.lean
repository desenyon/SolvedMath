module
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
namespace QP
open Equiv Equiv.Perm Finset Matrix
abbrev Ix (n : ℕ) := Fin n
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Tensor (R : Type) (n : ℕ) := Fin n → Fin n → Fin n → Fin n → R
abbrev P (n : ℕ) := Perm (Fin n)
variable {n : ℕ}

def sgn (σ : P n) : ℂ := (sign σ : ℤ)
def gamma (T : Tensor ℂ n) : ℂ :=
  ∑ σ : P n, ∑ ρ : P n, ∑ τ : P n,
    sgn σ * sgn ρ * sgn τ * ∏ a, T a (σ a) (ρ a) (τ a)

def coeff (H : Sq n →ₗ[ℂ] Sq n) : Tensor ℂ n :=
  fun a b i j => H (single a b 1) i j

def mixed (A : Fin n → Sq n) : ℂ :=
  (∑ ρ : P n, ∑ τ : P n, sgn ρ * sgn τ * ∏ a, A a (ρ a) (τ a)) / n.factorial

def phi (H : Sq n →ₗ[ℂ] Sq n) : ℂ :=
  ∑ σ : P n, sgn σ * mixed (fun a => H (single a (σ a) 1))

theorem phi_gamma (H : Sq n →ₗ[ℂ] Sq n) : phi H = gamma (coeff H) / n.factorial := by
  simp only [phi,mixed,gamma,coeff,← mul_div_assoc,mul_sum,sum_div,mul_assoc]

def liftP (b : Fin (n+1)) (σ : P n) : P (n+1) := decomposeFin.symm (b,σ)
def jump (b : Fin (n+1)) (i : Fin n) : Fin (n+1) := swap 0 b i.succ
def eps (b : Fin (n+1)) : ℂ := if b = 0 then 1 else -1

theorem sum_heads (f : P (n+1) → ℂ) :
    ∑ σ, f σ = ∑ b : Fin (n+1), ∑ σ : P n, f (liftP b σ) := by
  rw [← Equiv.sum_comp decomposeFin.symm f, Fintype.sum_prod_type]
  rfl

theorem lift_sign (b : Fin (n+1)) (σ : P n) :
    sgn (liftP b σ) = eps b * sgn σ := by
  unfold liftP sgn eps
  rw [decomposeFin.symm_sign]
  split <;> simp

theorem gamma_step (T : Tensor ℂ (n+1)) :
    gamma T = ∑ b, ∑ i, ∑ j,
      eps b * eps i * eps j * T 0 b i j *
        gamma (fun a u v w : Fin n => T a.succ (jump b u) (jump i v) (jump j w)) := by
  unfold gamma
  simp_rw [sum_heads (n:=n),mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext σ; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro τ _
  rw [Fin.prod_univ_succ,lift_sign,lift_sign,lift_sign]
  simp only [liftP,decomposeFin_symm_apply_zero,decomposeFin_symm_apply_succ,jump]
  ring

theorem gamma_zero (T : Tensor ℂ 0) : gamma T = 1 := by simp [gamma,sgn]
end QP
