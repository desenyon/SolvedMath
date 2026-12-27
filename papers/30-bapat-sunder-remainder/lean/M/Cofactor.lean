module
public import M.Mark
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Matrix
variable {K : Type} [Fintype K] [DecidableEq K] {n : ℕ}

def cofactor (A : Matrix K K ℝ) : Matrix K K ℝ :=
  Matrix.of fun i j => ∑ σ : Perm K, if σ j = i then term A σ else 0

def insertAt (i j : Fin (n+1)) (τ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (finSuccEquiv' j).trans (τ.optionCongr.trans (finSuccEquiv' i).symm)

theorem at_deleted (i j : Fin (n+1)) (τ : Perm (Fin n)) : insertAt i j τ j = i := by
  have a : finSuccEquiv' j j = none := (finSuccEquiv' j).eq_symm_apply.mp (finSuccEquiv'_symm_none j).symm
  simp [insertAt,a]

theorem at_kept (i j : Fin (n+1)) (τ : Perm (Fin n)) (k : Fin n) :
    insertAt i j τ (j.succAbove k) = i.succAbove (τ k) := by simp [insertAt]

theorem insert_inj (i j : Fin (n+1)) : Function.Injective (insertAt i j) := by
  intro τ ρ e
  apply Equiv.ext
  intro k
  have h := Equiv.congr_fun e (j.succAbove k)
  rw [at_kept,at_kept] at h
  exact i.succAbove_right_injective h

theorem insert_onto {i j : Fin (n+1)} {σ : Perm (Fin (n+1))} (h : σ j = i) :
    σ ∈ Set.range (insertAt i j) := by
  let e := (finSuccAboveEquiv j).trans
    ((subtypeEquiv σ (p:=fun x => x ≠ j) (q:=fun x => x ≠ i)
      (fun x => by rw [←h]; simp)).trans (finSuccAboveEquiv i).symm)
  refine ⟨e,Equiv.ext fun k => ?_⟩
  refine Fin.succAboveCases j ?_ (fun x => ?_) k
  · rw [at_deleted,h]
  rw [at_kept]
  change ((finSuccAboveEquiv i) (e x)).val = _
  unfold e
  rw [Equiv.trans_apply,Equiv.trans_apply,apply_symm_apply]
  rfl

theorem cofactor_minor (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i j : Fin (n+1)) :
    cofactor A i j = A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [cofactor,of_apply,permanent,mul_sum]
  symm
  apply Fintype.sum_of_injective _ (insert_inj i j)
  · intro σ hs
    exact ite_eq_right (fun h => hs (insert_onto h))
  intro τ
  rw [ite_eq_left (at_deleted i j τ),term,Fin.prod_univ_succAbove _ j,at_deleted]
  simp only [at_kept,submatrix_apply]

theorem cofactor_hermitian {A : Matrix K K ℝ} (h : A.IsHermitian) :
    (cofactor A).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply,star_trivial,cofactor,of_apply,of_apply]
  apply Fintype.sum_equiv (Equiv.inv (Perm K))
  intro σ
  change (if σ i = j then term A σ else 0) = if σ.symm j = i then term A σ.symm else 0
  simp only [Equiv.symm_apply_eq,eq_comm (a:=j)]
  congr 1
  symm
  apply Fintype.prod_equiv σ.symm
  intro k
  rw [apply_symm_apply]
  exact h.apply _ _

end Remainder
