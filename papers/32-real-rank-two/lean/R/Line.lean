module
public import R.Block
@[expose] public section
noncomputable section
namespace Plane
open Finset
variable {I : Type} [DecidableEq I] (a b : I → ℝ) (s : Finset I)

def numLine (k : ℕ) : ℝ := if k = 0 then 0 else fac (k-1)*deleted a b s (k-1) (k-1)
def denLine (k : ℕ) : ℝ := fac (k+1)*seqP a b s k^2

theorem diag_line (k : ℕ) :
    (∑ i ∈ range (2*k+1), base k i*seqP a b s i*seqP a b s (2*k-i)) =
      sharp*denLine a b s k-numLine a b s k := by
  rw [base_sum,denLine,numLine]
  cases k with
  | zero => simp; ring
  | succ k =>
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,deleted_diag,
      fac_succ k]
    push_cast
    ring

theorem correction_line (near : Bool) (k : ℕ) :
    (∑ i ∈ range (2*k+1), (-1:ℝ)^i*corr near k*seqP a b s i*seqP a b s (2*k-i)) =
      adjustment near k*sqSeq a b s k := by
  rw [adjustment,mul_comm ((-1:ℝ)^k),mul_assoc,alt_identity,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem term_line (near : Bool) (k : ℕ) :
    (∑ i ∈ range (2*k+1), term near (seqP a b s) k i) =
      sharp * denLine a b s k - numLine a b s k - adjustment near k * sqSeq a b s k := by
  simp only [term,sub_mul,sum_sub_distrib]
  rw [diag_line,correction_line]

theorem line_ineq {n : ℕ} (hn : 40 ≤ n) (hs : s.card < 2*n) :
    ∑ k ∈ range (2*n), numLine a b s k ≤ sharp * ∑ k ∈ range (2*n), denLine a b s k := by
  obtain ⟨near,h⟩ := correction_pos (shape_sq a b s) (show 5 ≤ 2*n by omega)
  have ht := block_pos near hn (seqP a b s) (fun i hi => seq_vanish a b s i (by omega))
  simp only [term_line,sum_sub_distrib,←mul_sum] at ht
  linarith
end Plane
