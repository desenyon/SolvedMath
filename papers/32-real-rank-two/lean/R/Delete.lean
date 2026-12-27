module
public import R.Binary
@[expose] public section
noncomputable section
namespace Plane
open Finset Polynomial
variable {I : Type} [DecidableEq I] (a b : I → ℝ) (s : Finset I)

def deleted (i j : ℕ) := ∑ r ∈ s, a r ^ 2 * seqP a b (s.erase r) i * seqP a b (s.erase r) j

theorem diff_seq (i : ℕ) :
    ((i:ℝ)+1)*seqP a b s (i+1) = ∑ r ∈ s, a r * seqP a b (s.erase r) i := by
  rw [mul_comm,seqP,←coeff_derivative,prodLin,derivative_prod_finset,finsetSum_coeff]
  refine sum_congr rfl fun r _ => ?_
  have e : derivative (lin (a r) (b r)) = C (a r) := by simp [lin]
  rw [e,coeff_mul_C,mul_comm]; rfl

theorem cut_succ {r : I} (hr : r ∈ s) (i : ℕ) :
    seqP a b s (i+1) = b r * seqP a b (s.erase r) (i+1)+a r * seqP a b (s.erase r) i := by
  simpa only [insert_erase hr] using insert_succ a b (s.erase r) (notMem_erase r s) i

theorem cut_zero {r : I} (hr : r ∈ s) : seqP a b s 0 = b r * seqP a b (s.erase r) 0 := by
  simpa only [insert_erase hr] using insert_zero a b (s.erase r) (notMem_erase r s)

theorem del_zero (j : ℕ) :
    deleted a b s 0 j = (((0:ℕ):ℝ)+1)*seqP a b s (0+1)*seqP a b s (j+1) -
      (((j+1:ℕ):ℝ)+1)*seqP a b s (j+1+1)*seqP a b s 0 := by
  rw [diff_seq,diff_seq,sum_mul,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [cut_succ a b s hr j,cut_zero a b s hr]
  ring

theorem del_step (i j : ℕ) :
    deleted a b s (i+1) j = deleted a b s i (j+1) +
      (((i+1:ℕ):ℝ)+1)*seqP a b s (i+1+1)*seqP a b s (j+1) -
      (((j+1:ℕ):ℝ)+1)*seqP a b s (j+1+1)*seqP a b s (i+1) := by
  rw [diff_seq,diff_seq,sum_mul,sum_mul,deleted,deleted,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [cut_succ a b s hr j,cut_succ a b s hr i]
  ring

theorem del_eq (i j : ℕ) :
    deleted a b s i j = ((i:ℝ)+1)*seqP a b s (i+1)*seqP a b s (j+1) -
      ∑ r ∈ range (i+1), ((i:ℝ)+j+2-2*r)*seqP a b s r*seqP a b s (i+j+2-r) := by
  induction i generalizing j with
  | zero =>
    rw [del_zero,sum_range_one]
    simp only [zero_add,Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.sub_zero]
    ring
  | succ i ih =>
    rw [del_step,ih,sum_range_succ _ (i+1)]
    simp only [show i+1+j=i+(j+1) by omega,show i+(j+1)+2-(i+1)=j+1+1 by omega,
      Nat.cast_add,Nat.cast_one]
    simp_rw [show (i:ℝ)+1+j=i+(j+1:ℝ) by ring]
    ring

theorem deleted_diag (k : ℕ) :
    deleted a b s k k = (k+1:ℝ)*seqP a b s (k+1)^2 -
      ∑ r ∈ range (k+1), 2*((k+1:ℝ)-r)*seqP a b s r*seqP a b s (2*(k+1)-r) := by
  rw [del_eq,show k+k+2=2*(k+1) by omega,sq,←mul_assoc]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring
end Plane
