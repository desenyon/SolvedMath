module
public import C.Board
@[expose] public section
noncomputable section
namespace Chir
open Finset Matrix Equiv
set_option maxHeartbeats 1000000

theorem isum_eq (n : ℕ) (f : Fin n → ℤ) : isum n f = ∑ i, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih, Fin.sum_univ_succ]

theorem norm_check : ∀ i,
    total 11 (fun j => (up i j).natAbs) + total 14 (fun j => (low i j).natAbs) ≤ 64 := by
  decide +kernel

theorem sgn_abs (b : Bool) : (sgn b).natAbs = 1 := by cases b <;> decide

theorem offset_norm (v : Bits 11) (i : Fin 25) :
    normrow (low i) (offset v i) ≤ 64 := by
  have h := norm_check i
  rw [total_eq,total_eq] at h
  unfold normrow offset
  rw [isum_eq]
  apply le_trans _ h
  apply Nat.add_le_add_right
  simpa only [Int.natAbs_mul,sgn_abs,mul_one] using
    Int.natAbs_sum_le univ (fun j => up i j * sgn (v j))

theorem split_prod (u : Bits 14) (v : Bits 11) :
    (∏ j, sgn (joined (u,v) j)) = parity 14 u * parity 11 v := by
  rw [←Equiv.prod_comp slots (fun j => sgn (joined (u,v) j)), Fintype.prod_sum_type]
  simp only [joined_slot,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem split_sum (u : Bits 14) (v : Bits 11) (i : Fin 25) :
    (∑ j, board j (columns i) * sgn (joined (u,v) j)) = row (low i) (offset v i) u := by
  rw [←Equiv.sum_comp slots (fun j => board j (columns i) * sgn (joined (u,v) j)),
      Fintype.sum_sum_type,add_comm,row,offset,isum_eq]
  simp only [joined_slot,Sum.elim_inl,Sum.elim_inr]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => congrArg (· * sgn (v j)) (up_ok i j))
    (sum_congr rfl fun j _ => congrArg (· * sgn (u j)) (low_ok i j))

theorem piece_tab (v : Bits 11) :
    piece v = parity 11 v *
      ∑ u, parity 14 u * ∏ i, row (low i) (offset v i) u := by
  rw [piece,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [term,split_prod,←Equiv.prod_comp columns
    (fun i => ∑ j, board j i * sgn (joined (u,v) j))]
  simp only [split_sum]
  ring

theorem cert_val (k : ℕ) : (piece (decode k) : Resid) =
    (parity 11 (decode k) : Resid) * (cert k : Resid) := by
  rw [piece_tab,cert,tab_eq (by decide) _ _ (offset_norm _),Int.cast_mul]

end Chir
