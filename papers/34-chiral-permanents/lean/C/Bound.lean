module
public import C.Bridge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace Chir
open Matrix Finset Equiv

def nprod : (n : ℕ) → (Fin n → ℕ) → ℕ
| 0,_ => 1
| n+1,f => f 0 * nprod n (fun i => f i.succ)

theorem nprod_eq (n : ℕ) (f : Fin n → ℕ) : nprod n f = ∏ i, f i := by
  induction n with
  | zero => simp [nprod]
  | succ n ih => rw [nprod,ih,Fin.prod_univ_succ]

def charge (i : Fin 25) : ℕ :=
  total 14 (fun j => (low i j).natAbs) + total 11 (fun j => (up i j).natAbs)

set_option maxHeartbeats 1000000 in
theorem charges : nprod 25 charge ≤ 2^128 := by decide +kernel

theorem col_charge (i : Fin 25) : (∑ j, |board j (columns i)|) = (charge i : ℤ) := by
  rw [←Equiv.sum_comp slots (fun j => |board j (columns i)|), Fintype.sum_sum_type,
    charge,total_eq,total_eq,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [Int.natCast_natAbs]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => congrArg abs (low_ok i j))
    (sum_congr rfl fun j _ => congrArg abs (up_ok i j))

theorem term_bound (u : Point → Bool) : |term board u| ≤ 2^128 := by
  have s (b : Bool) : |sgn b| = 1 := by cases b <;> decide
  rw [term,abs_mul,←Equiv.prod_comp columns (fun i => ∑ j, board j i * sgn (u j)),
    abs_prod,abs_prod]
  simp only [s,prod_const_one,one_mul]
  have c : (∏ i, (charge i : ℤ)) ≤ 2^128 := by
    rw [←Nat.cast_prod,←nprod_eq]
    exact_mod_cast charges
  apply le_trans _ c
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [←col_charge]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [abs_mul,s,mul_one,le_refl]

theorem board_bound : |(2:ℤ)^25 * board.permanent| ≤ 2^153 := by
  have h := glynn board
  rw [show Fintype.card Point = 25 by simp [Point]] at h
  rw [h]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_card_nsmul _ _ ((2:ℤ)^128) fun i _ => term_bound i)
  simp only [card_univ,Fintype.card_fun,Fintype.card_bool,show Fintype.card Point = 25 by simp [Point],nsmul_eq_mul]
  norm_num

end Chir
