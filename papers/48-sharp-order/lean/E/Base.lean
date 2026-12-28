module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical

variable {F : Type} [Field F] {m n : ℕ}

abbrev V (F : Type) (n : ℕ) := Fin n → F
abbrev Arr (F : Type) (n m : ℕ) := Fin m → V F n

def pm (A : Arr F n n) : F := (Matrix.of A).permanent

def tr (A : Arr F n m) : Arr F m n := fun i j => A j i

theorem pm_tr (A : Arr F n n) : pm (tr A) = pm A :=
  Matrix.permanent_transpose _

theorem pm_cols (A : Arr F n n) (e : Perm (Fin n)) :
    pm (fun j => A (e j)) = pm A :=
  Matrix.permanent_permute_cols e (Matrix.of A)

theorem pm_rows (A : Arr F n n) (e : Perm (Fin n)) :
    pm (fun i j => A i (e j)) = pm A :=
  Matrix.permanent_permute_rows e (Matrix.of A)

def skipAt (i : Fin (n+1)) (j : Fin n) := swap 0 i j.succ

theorem skipAt_inj (i : Fin (n+1)) : Function.Injective (skipAt i) :=
  (swap 0 i).injective.comp (Fin.succ_injective n)

@[simp] theorem skipAt_zero (j : Fin n) : skipAt 0 j = j.succ := by simp [skipAt]

@[simp] theorem skipAt_ne (i : Fin (n+1)) (j : Fin n) : skipAt i j ≠ i := by
  have e := (swap 0 i).injective.ne (Fin.succ_ne_zero j)
  simpa [skipAt] using e

def cut {α : Type} (i : Fin (n+1)) (x : Fin (n+1) → α) := fun j => x (skipAt i j)

def add {α : Type} (a : α) (x : Fin n → α) : Fin (n+1) → α := Fin.cons a x

@[simp] theorem add_zero {α : Type} (a : α) (x : Fin n → α) : add a x 0 = a := rfl
@[simp] theorem add_succ {α : Type} (a : α) (x : Fin n → α) (i : Fin n) :
    add a x i.succ = x i := by simp [add]

theorem laplace (A : Arr F (n+1) (n+1)) :
    pm A = ∑ i, A 0 i * pm (fun j : Fin n => cut i (A j.succ)) := by
  rw [← pm_tr,pm,Matrix.permanent,← Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← pm_tr,pm,Matrix.permanent,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  simp [tr,cut,skipAt,Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]

def minor (A : Arr F n m) (r : Fin m → Fin n) := pm (fun j i => A j (r i))

def Bad (A : Arr F n m) := ∀ r : Fin m → Fin n, Function.Injective r → minor A r = 0

theorem expand (A : Arr F n m) (x : V F n) (r : Fin (m+1) → Fin n) :
    minor (add x A) r = ∑ i, x (r i) * minor A (cut i r) := by
  unfold minor
  rw [laplace]
  rfl

theorem cut_inj {r : Fin (m+1) → Fin n} (hr : Function.Injective r) (i : Fin (m+1)) :
    Function.Injective (cut i r) := hr.comp (skipAt_inj _)

theorem Bad.cons {A : Arr F n m} (h : Bad A) (x : V F n) : Bad (add x A) := by
  intro r hr
  rw [expand]
  exact sum_eq_zero fun i _ => by rw [h _ (cut_inj hr i),mul_zero]

theorem minor_cols (A : Arr F n m) (r : Fin m → Fin n) (e : Perm (Fin m)) :
    minor (fun j => A (e j)) r = minor A r :=
  pm_cols (fun j i => A j (r i)) e

theorem Bad.cols {A : Arr F n m} (h : Bad A) (e : Perm (Fin m)) :
    Bad (fun j => A (e j)) := fun r hr => (minor_cols A r e).trans (h r hr)

theorem head_cut {α : Type} (A : Fin (m+1) → α) (i : Fin (m+1)) :
    add (A i) (cut i A) = fun j => A (swap 0 i j) := by
  funext j
  cases j using Fin.cases <;> simp [cut,skipAt]

theorem cut_zero {α : Type} (x : α) (A : Fin m → α) : cut 0 (add x A) = A := by
  ext
  simp [cut]

theorem cut_one {α : Type} (x y : α) (A : Fin m → α) :
    cut (Fin.succ (0 : Fin (m+1))) (add x (add y A)) = add x A := by
  funext j
  cases j using Fin.cases with
  | zero => simp [cut,skipAt]
  | succ i =>
    have h : i.succ.succ ≠ (1 : Fin (m+2)) := by rw [← Fin.succ_zero_eq_one]; exact (Fin.succ_injective _).ne (Fin.succ_ne_zero i)
    simp [cut,skipAt,swap_apply_def,h]

theorem minor_flip (A : Arr F n m) (x y : V F n) (r : Fin (m+2) → Fin n) :
    minor (add x (add y A)) r = minor (add y (add x A)) r := by
  have g := head_cut (add x (add y A)) (Fin.succ 0)
  rw [cut_one,add_succ,add_zero] at g
  rw [g,minor_cols]

theorem minor_sub (A : Arr F n m) (x y : V F n) (r : Fin (m+1) → Fin n) :
    minor (add (x-y) A) r = minor (add x A) r - minor (add y A) r := by
  simp only [expand,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem bad_empty (A : Arr F n 0) : ¬ Bad A := by
  intro h
  have g := h Fin.elim0 (by intro i;exact Fin.elim0 i)
  simp [minor,pm,Matrix.permanent_isEmpty] at g
