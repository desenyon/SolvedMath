module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transposition
open Finset Real

def bump (t d : ℝ) : ℝ := log (max 1 (t/d))
def cap (t d : ℝ) : ℝ := (1 + bump t d) / max t d

theorem bump_lo {t d : ℝ} (hd : 0 < d) (h : d ≤ t) : bump t d = log (t/d) := by
  rw [bump,max_eq_right ((one_le_div hd).mpr h)]

theorem bump_hi {t d : ℝ} (hd : 0 < d) (h : t ≤ d) : bump t d = 0 := by
  rw [bump,max_eq_left ((div_le_one hd).mpr h),log_one]

theorem cap_hi {t d : ℝ} (hd : 0 < d) (h : t ≤ d) : cap t d = 1/d := by
  rw [cap,bump_hi hd h,add_zero,max_eq_right h]

theorem cap_le {t d : ℝ} (ht : 0 < t) :
    cap t d ≤ (1 + bump t d)/t := by
  have h : 0 ≤ bump t d := log_nonneg (le_max_left _ _)
  exact div_le_div_of_nonneg_left (by positivity) ht (le_max_left _ _)

theorem cap_step {t u d : ℝ} (hd : 0 < d) (ht : 0 < t) (htu : t ≤ u) :
    cap t d ≤ cap u d + (1/t - 1/u) * bump u d := by
  have hu := ht.trans_le htu
  have loglow (a : ℝ) (ha : 0 < a) : 1 - a/u ≤ log (u/a) := by
    have h := log_le_sub_one_of_pos (div_pos ha hu)
    rw [log_div ha.ne' hu.ne'] at h
    rw [log_div hu.ne' ha.ne']
    linarith
  rcases le_total u d with h|h
  · rw [cap_hi hd h,cap_hi hd (htu.trans h),bump_hi hd h,mul_zero,add_zero]
  change cap t d ≤ (1 + bump u d) / max u d + _
  rw [max_eq_left h,bump_lo hd h]
  rcases le_total t d with htd|htd
  · rw [cap_hi hd htd]
    have e := loglow d hd
    have c : 0 ≤ log (u/d) := log_nonneg ((one_le_div hd).mpr h)
    have f := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ht htd) c
    have g := div_le_div_of_nonneg_right e hd.le
    field_simp at f g ⊢
    linarith only [mul_le_mul_of_nonneg_right f hu.le, mul_le_mul_of_nonneg_right g ht.le]
  · rw [cap,max_eq_left htd,bump_lo hd htd,log_div ht.ne' hd.ne',log_div hu.ne' hd.ne']
    have e := loglow t ht
    rw [log_div hu.ne' ht.ne'] at e
    field_simp at e ⊢
    linarith

variable {I : Type} [Fintype I]
def jumps (t : ℝ) (d : I → ℝ) := ∑ i, bump t (d i)
def capped (t : ℝ) (d : I → ℝ) := ∑ i, cap t (d i)

omit [Fintype I] in
theorem near_sum (s : Finset I) (d : I → ℝ) (hd : ∀ i, 0 < d i)
    {k : ℝ} (hk : 1 ≤ k) :
    (∑ i ∈ s, (1/d i - cap k (d i))) ≤ ∏ i ∈ s, max 1 (2*k/d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hp : 1 ≤ ∏ j ∈ s, max 1 (2*k/d j) :=
      Finset.one_le_prod₀ (fun j _ => le_max_left _ _)
    have hr := hd i
    rcases le_total k (d i) with h|h
    · rw [cap_hi hr h,sub_self,zero_add]
      exact ih.trans (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
    have h1 : 1 + 1/d i ≤ max 1 (2*k/d i) := by
      apply le_trans _ (le_max_right _ _)
      field_simp; linarith
    have h2 : 0 ≤ cap k (d i) := by
      have : 0 ≤ bump k (d i) := log_nonneg (le_max_left _ _)
      unfold cap; positivity
    have a := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hp)
    have b := le_mul_of_one_le_right (by positivity : 0 ≤ 1/d i) hp
    linarith

theorem total_near (d : I → ℝ) (hd : ∀ i, 0 < d i) {k : ℝ} (hk : 1 ≤ k) :
    (∑ i, 1/d i) ≤ capped k d + exp (jumps (2*k) d) := by
  have h := near_sum univ d hd hk
  rw [sum_sub_distrib] at h
  unfold jumps capped bump
  rw [exp_sum]
  have e (i : I) : exp (log (max 1 (2*k/d i))) = max 1 (2*k/d i) := exp_log (by positivity)
  simp_rw [e]
  linarith
end Transposition
