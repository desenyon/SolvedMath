module
public import R.Corrections
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section
namespace Plane
open Finset Polynomial
variable {I : Type} (a b : I → ℝ) (s : Finset I)

def lin (a b : ℝ) : ℝ[X] := C b + C a * X
def prodLin := ∏ i ∈ s, lin (a i) (b i)
def seqP : ℕ → ℝ := (prodLin a b s).coeff
def sqSeq := seqP (fun i => a i ^ 2) (fun i => b i ^ 2) s

theorem lin_zero (c d : ℝ) (p : ℝ[X]) :
    (lin c d * p).coeff 0 = d*p.coeff 0 := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]

theorem lin_succ (c d : ℝ) (p : ℝ[X]) (k : ℕ) :
    (lin c d * p).coeff (k+1) = d*p.coeff (k+1)+c*p.coeff k := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul]

variable [DecidableEq I]

theorem insert_zero {i : I} (hi : i ∉ s) :
    seqP a b (insert i s) 0 = b i*seqP a b s 0 := by
  simp only [seqP,prodLin,prod_insert hi,lin_zero]

theorem insert_succ {i : I} (hi : i ∉ s) (k : ℕ) :
    seqP a b (insert i s) (k+1) = b i*seqP a b s (k+1)+a i*seqP a b s k := by
  simp only [seqP,prodLin,prod_insert hi,lin_succ]

omit [DecidableEq I] in
@[simp] theorem empty_seq (k : ℕ) : seqP a b ∅ k = if k=0 then 1 else 0 := by
  simp only [seqP,prodLin,prod_empty,coeff_one]

theorem seq_vanish (k : ℕ) (h : s.card < k) : seqP a b s k = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [show k ≠ 0 by omega]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    cases k with
    | zero => omega
    | succ k => rw [insert_succ _ _ _ hi,ih k (by omega),ih (k+1) (by omega)]; ring

theorem shape_sq : Shape (moments (sqSeq a b s)) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : moments (sqSeq a b ∅) = (fun i => if i=0 then 1 else 0) := by
      funext i
      by_cases h : i = 0 <;> simp [sqSeq,moments,h]
    rw [e]; exact shape_one
  | @insert i s hi ih =>
    have e : moments (sqSeq a b (insert i s)) =
        addFactor (b i ^ 2) (a i ^ 2) (moments (sqSeq a b s)) := by
      funext k
      cases k with
      | zero => simp [moments,sqSeq,insert_zero _ _ _ hi,addFactor]
      | succ k =>
        rw [moments,sqSeq,insert_succ _ _ _ hi]
        simp only [addFactor,moments,sqSeq,fac_succ,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
        ring
    rw [e]
    exact ih.step (sq_nonneg _) (sq_nonneg _)

theorem neg_seq (k : ℕ) : seqP (-a) b s k = (-1:ℝ)^k * seqP a b s k := by
  induction s using Finset.induction_on generalizing k with
  | empty => by_cases e : k = 0 <;> simp [e]
  | @insert i s hi ih =>
    cases k with
    | zero => simp only [insert_zero _ _ _ hi,ih 0]; ring
    | succ k =>
      simp only [insert_succ _ _ _ hi,ih (k+1),ih k,Pi.neg_apply,pow_succ]
      ring

omit [DecidableEq I] in
theorem square_identity :
    prodLin (-a) b s * prodLin a b s =
    expand ℝ 2 (prodLin (-(fun i => a i^2)) (fun i => b i^2) s) := by
  unfold prodLin
  rw [←prod_mul_distrib,map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [lin,map_add,map_mul,expand_C,expand_X,Pi.neg_apply,map_neg,map_pow]
  ring

theorem alt_identity (k : ℕ) :
    (-1:ℝ)^k * sqSeq a b s k =
      ∑ i ∈ range (2*k+1), (-1:ℝ)^i * seqP a b s i * seqP a b s (2*k-i) := by
  rw [sqSeq,←neg_seq,seqP,←coeff_expand_mul' (by decide : 0 < 2),←square_identity,coeff_mul]
  refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => seqP (-a) b s i * seqP a b s j) (2*k)).trans ?_
  simp_rw [neg_seq]
end Plane
