module
public import C.Data
public import C.Glynn
public import Mathlib.LinearAlgebra.Matrix.Kronecker


@[expose] public section
namespace Chir
open Equiv Matrix
open scoped Kronecker
set_option maxHeartbeats 2000000
abbrev Point := Fin 5 × Fin 5

def skew : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of (fun j =>
  if j.val = 0 then (fun i => if i.val = 1 then 1 else if i.val = 2 then 1 else if i.val = 3 then 1 else if i.val = 4 then 4 else 0) else
  if j.val = 1 then (fun i => if i.val = 0 then -1 else if i.val = 2 then -4 else if i.val = 3 then 1 else if i.val = 4 then -1 else 0) else
  if j.val = 2 then (fun i => if i.val = 0 then -1 else if i.val = 1 then 4 else if i.val = 3 then -2 else 0) else
  if j.val = 3 then (fun i => if i.val = 0 then -1 else if i.val = 1 then -1 else if i.val = 2 then 2 else 0) else
  if j.val = 4 then (fun i => if i.val = 0 then -4 else if i.val = 1 then 1 else 0) else
  fun _ => 0)
def board := skew ⊗ₖ skew

def pLow (i : Fin 14) : Point :=
  if i.val = 0 then (0,4) else
  if i.val = 1 then (1,3) else
  if i.val = 2 then (1,4) else
  if i.val = 3 then (2,3) else
  if i.val = 4 then (2,4) else
  if i.val = 5 then (3,1) else
  if i.val = 6 then (3,2) else
  if i.val = 7 then (3,3) else
  if i.val = 8 then (3,4) else
  if i.val = 9 then (4,0) else
  if i.val = 10 then (4,1) else
  if i.val = 11 then (4,2) else
  if i.val = 12 then (4,3) else (4,4)

def pUp (i : Fin 11) : Point :=
  if i.val = 0 then (0,1) else
  if i.val = 1 then (0,2) else
  if i.val = 2 then (0,3) else
  if i.val = 3 then (1,2) else
  if i.val = 4 then (1,0) else
  if i.val = 5 then (2,0) else
  if i.val = 6 then (3,0) else
  if i.val = 7 then (2,1) else
  if i.val = 8 then (1,1) else
  if i.val = 9 then (2,2) else (0,0)

def col (i : Fin 25) : Point := (⟨i.val / 5, by omega⟩,⟨i.val % 5, by omega⟩)

def slot : Fin 14 ⊕ Fin 11 → Point := Sum.elim pLow pUp

noncomputable section
def columns : Fin 25 ≃ Point :=
  Equiv.ofBijective col ((Fintype.bijective_iff_injective_and_card col).mpr
    ⟨by exact (by decide +kernel : ∀ i j, col i = col j → i = j),by simp [Point]⟩)

def slots : Fin 14 ⊕ Fin 11 ≃ Point :=
  Equiv.ofBijective slot ((Fintype.bijective_iff_injective_and_card slot).mpr
    ⟨by exact (by decide +kernel : ∀ i j, slot i = slot j → i = j),by simp [Point]⟩)

theorem low_ok : ∀ i j, board (pLow j) (col i) = low i j := by decide +kernel

theorem up_ok : ∀ i j, board (pUp j) (col i) = up i j := by decide +kernel

theorem skew_ok : skewᵀ = -skew := by
  exact Matrix.ext (by decide +kernel : ∀ i j, skew j i = -skew i j)

def joined : Bits 14 × Bits 11 ≃ (Point → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr slots (Equiv.refl _))

theorem joined_slot (u : Bits 14) (v : Bits 11) (k : Fin 14 ⊕ Fin 11) :
    joined (u,v) (slots k) = Sum.elim u v k := by
  simp only [joined,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply]
  cases k <;> rfl

def piece (v : Bits 11) : ℤ := ∑ u, term board (joined (u,v))

theorem board_eq : (2:ℤ)^25 * board.permanent = ∑ v, piece v := by
  have h := glynn board
  rw [show Fintype.card Point = 25 by simp [Point],←Equiv.sum_comp joined,Fintype.sum_prod_type,Finset.sum_comm] at h
  exact h

end
end Chir
