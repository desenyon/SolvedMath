module
public import R.Line

@[expose] public section
noncomputable section
namespace Plane
open Finset Real
variable {I : Type} [DecidableEq I] (a b : I → ℝ) (s : Finset I)

theorem seq_scale (c : ℝ) (k : ℕ) :
    seqP a (fun i => c*b i) s k = c^(s.card-k)*seqP a b s k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    by_cases h : k = 0 <;> simp [h]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    cases k with
    | zero =>
      rw [insert_zero _ _ _ hi,insert_zero _ _ _ hi,ih,Nat.sub_zero,Nat.sub_zero,pow_succ]
      ring
    | succ k =>
      rw [insert_succ _ _ _ hi,insert_succ _ _ _ hi,ih,ih,Nat.add_sub_add_right]
      by_cases h : k+1 ≤ s.card
      · rw [show s.card-k=s.card-(k+1)+1 by omega,pow_succ]
        ring
      · rw [seq_vanish a b s (k+1) (by omega)]
        ring

theorem sq_scale {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    seqP a (fun i => √t*b i) s k ^ 2 = t^(s.card-k)*seqP a b s k ^ 2 := by
  rw [seq_scale,mul_pow,←pow_mul,mul_comm (s.card-k) 2,pow_mul,sq_sqrt ht]

theorem den_scale {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    denLine a (fun i => √t*b i) s k = t^(s.card-k)*denLine a b s k := by
  rw [denLine,denLine,sq_scale a b s ht]
  ring

theorem num_scale {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    numLine a (fun i => √t*b i) s k = t^(s.card-k)*numLine a b s k := by
  cases k with
  | zero => simp [numLine]
  | succ k =>
    simp only [numLine,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,deleted,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc (a i^2),←sq,sq_scale a b _ ht,card_erase_of_mem hi,
      show s.card-1-k=s.card-(k+1) by omega]
    ring

theorem scaled {n : ℕ} (hn : 40 ≤ n) (hs : s.card < 2*n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ range (2*n), t^(s.card-k)*numLine a b s k ≤
    sharp * ∑ k ∈ range (2*n), t^(s.card-k)*denLine a b s k := by
  simpa only [num_scale a b s ht,den_scale a b s ht] using line_ineq a (fun i => √t*b i) s hn hs
end Plane
