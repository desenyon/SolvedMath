module
public import C.Tally
public import C.Bound
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace Chir
open Finset Matrix
open scoped Kronecker

theorem certified_value :
    board.permanent = 105856963956021657600 := by
  have h := scan_ok goodRoot 11 0 (by rw [range11at0])
  rw [range11at0] at h
  simp only [zero_add,show (2:ℕ)^11=2048 by decide,←all_bits] at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k,hk⟩ := h
  have hb := abs_le.mp board_bound
  norm_num [bound] at hk hb
  omega

def skewReal : Matrix (Fin 5) (Fin 5) ℝ := skew.map (Int.cast : ℤ → ℝ)

theorem skew_real :
    skewRealᵀ = -skewReal ∧
    (skewReal ⊗ₖ skewReal).permanent = 105856963956021657600 ∧
    (0:ℝ) < (skewReal ⊗ₖ skewReal).permanent := by
  have h : (skewReal ⊗ₖ skewReal).permanent = (board.permanent : ℝ) := by
    simp only [board,skewReal,permanent,kroneckerMap_apply,map_apply,
      Int.cast_sum,Int.cast_prod,Int.cast_mul]
  rw [h,certified_value]
  refine ⟨?_,by norm_num⟩
  ext i j
  have e := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => M i j) skew_ok
  change skew j i = - skew i j at e
  change (skew j i : ℝ) = -(skew i j : ℝ)
  rw [e,Int.cast_neg]

end Chir
