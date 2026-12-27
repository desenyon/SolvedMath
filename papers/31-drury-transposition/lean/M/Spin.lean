module
public import M.Letters
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Complex Modulus
open scoped ComplexConjugate

variable {s : ℕ}

def root (s : ℕ) := Complex.exp (2 * Real.pi * I / s)
def halfRoot (s : ℕ) := Complex.exp (Real.pi * I / s)

theorem root_ok (hs : 1 ≤ s) : IsPrimitiveRoot (root s) s :=
  isPrimitiveRoot_exp s (by omega)

theorem half_sq (s : ℕ) : halfRoot s ^ 2 = root s := by
  rw [halfRoot,sq,←Complex.exp_add,root]
  congr 1
  ring

theorem half_norm (hs : 1 ≤ s) : ‖halfRoot s‖ = 1 := by
  have e := (root_ok hs).norm'_eq_one (by omega)
  rw [←half_sq s,norm_pow] at e
  nlinarith [norm_nonneg (halfRoot s)]

theorem root_shift (j : Fin s) :
    root s ^ (finRotate s j).val = root s * root s ^ j.val := by
  cases s with
  | zero => exact Fin.elim0 j
  | succ k =>
    rw [coe_finRotate,←pow_succ']
    split
    next h =>
      subst j
      rw [Fin.val_last,pow_zero,(root_ok (by omega : 1 ≤ k+1)).pow_eq_one]
    rfl

def row (z : ℂ) (h : ℝ) (d : D) : ℂ := if d = 0 then conj z else if d = 1 then z else h

def point (z : ℂ) (h : ℝ) (d : D) : ℂ := if d = 0 then 1 else if d = 1 then z^2 else z*h

theorem unit_cancel {z : ℂ} (hz : ‖z‖ = 1) : z*conj z = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,hz]; norm_num

theorem factor_row {z : ℂ} (hz : ‖z‖ = 1) (h : ℝ) (d : D) :
    row z h d = conj z * point z h d := by
  have e := unit_cancel hz
  fin_cases d <;> norm_num [row,point]
  · linear_combination -z * e
  · linear_combination -(h:ℂ) * e

theorem row_prod (z : Fin s → ℂ) (hz : ∀ j, ‖z j‖=1) (h : ℝ) (x : Fin s → D) :
    word (fun j => row (z j) h) x =
      (∏ j, conj (z j)) * word (fun j => point (z j) h) x := by
  simp only [word,factor_row (hz _),prod_mul_distrib]

def circle (s : ℕ) (h : ℝ) (j : Fin s) := row (root s ^ j.val) h
def equator (s : ℕ) (j : Fin s) := row (halfRoot s ^ j.val) 0

theorem power_norm (j : Fin s) : ‖root s ^ j.val‖ = 1 := by
  rw [norm_pow,(root_ok (Nat.zero_lt_of_lt j.isLt)).norm'_eq_one ((Nat.zero_lt_of_lt j.isLt).ne'),one_pow]

theorem half_power_norm (j : Fin s) : ‖halfRoot s ^ j.val‖ = 1 := by
  rw [norm_pow,half_norm (Nat.zero_lt_of_lt j.isLt),one_pow]

theorem rotate_word (z : Fin s → ℂ) (hz : ∀ j, ‖z j‖=1) (h : ℝ)
    (a : D → ℂ) (ha : ∀ j : Fin s, ∀ d : D,
      point (z (finRotate s j)) h d = a d * point (z j) h d) (x : Fin s → D) :
    word (fun j => row (z j) h) (x ∘ (finRotate s).symm) =
      (∏ j, a (x j)) * word (fun j => row (z j) h) x := by
  rw [row_prod z hz,row_prod z hz]
  unfold word
  rw [←Equiv.prod_comp (finRotate s) (fun j => point (z j) h ((x ∘ (finRotate s).symm) j))]
  simp only [Function.comp_apply,symm_apply_apply,ha,prod_mul_distrib]
  ring

theorem circle_turn (h : ℝ) (x : Fin s → D) :
    word (circle s h) (x ∘ (finRotate s).symm) =
      root s ^ (2 * count x 1 + count x 2) * word (circle s h) x := by
  let a := fun d : D => if d = 0 then (1:ℂ) else if d = 1 then root s^2 else root s
  have e (j : Fin s) (d : D) :
      point (root s ^ (finRotate s j).val) h d = a d * point (root s ^ j.val) h d := by
    rw [root_shift]
    fin_cases d <;> norm_num [point,a] <;> ring
  unfold circle
  rw [rotate_word _ power_norm _ a e,prod_count]
  simp [a,pow_add,pow_mul]

theorem equator_turn (x : Fin s → D) :
    word (equator s) (x ∘ (finRotate s).symm) =
      root s ^ count x 1 * word (equator s) x := by
  let a := fun d : D => if d = 1 then root s else (1:ℂ)
  have e (j : Fin s) (d : D) :
      point (halfRoot s ^ (finRotate s j).val) 0 d =
        a d * point (halfRoot s ^ j.val) 0 d := by
    fin_cases d <;> norm_num [point,a]
    rw [←pow_mul,←pow_mul,mul_comm _ 2,mul_comm j.val 2,pow_mul,pow_mul,half_sq,←finRotate_apply j,root_shift]
  unfold equator
  rw [rotate_word _ half_power_norm _ a e,prod_count]
  simp [a]

end Remainder
