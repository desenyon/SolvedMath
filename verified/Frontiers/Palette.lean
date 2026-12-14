import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

noncomputable section
namespace Palette
open Finset Real

theorem ratio (s y : ℝ) (hy : 1 < y) : s + y^2 ≤ (s+1)*y ↔ y ≤ s := by
  rw [← sub_nonneg,show (s+1)*y-(s+y^2) = (s-y)*(y-1) by ring,
      mul_nonneg_iff_of_pos_right (sub_pos.mpr hy),sub_nonneg]

theorem binary (s : ℕ) : 4*(s+1)^2 ≤ 9*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    by_cases t : s < 2
    · have e : s = 0 ∨ s = 1 := by omega
      rcases e with rfl|rfl <;> decide
    · rw [pow_succ 2 s]
      nlinarith [Nat.mul_le_mul_right s (show 2 ≤ s by omega)]

/-- Average over the q possible ranks of the exposed color. -/
def harmonic (q : ℕ) := ∑ r ∈ range q, 1 / ((r:ℝ)+1)
def eta (q : ℕ) := (harmonic q - 1) / ((q:ℝ)-1)

theorem rank (q : ℕ) (hq : 2 ≤ q) (k : ℝ) (hk : 0 < k) :
    (∑ r ∈ range q, (r:ℝ) / (k*(r+1)*(q-1))) / q =
    (1-eta q)/(k*q) := by
  have a : 1 < (q:ℝ) := by exact_mod_cast hq
  have h (r : ℕ) : (r:ℝ)/(k*(r+1)*(q-1)) =
      (1-1/((r:ℝ)+1))/(k*(q-1)) := by
    have b : 0 < (q:ℝ)-1 := by linarith
    field_simp; ring_nf; simp
  simp_rw [h]
  rw [← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have b : 0 < (q:ℝ)-1 := by linarith
  unfold eta harmonic
  field_simp;ring_nf;simp

/-- Tangent estimate, given the elementary integral bounds for log(m!). -/
theorem tangent (m K f : ℝ) (hm : 1 ≤ m) (hK : m ≤ K)
    (h1 : f ≤ log m) (h2 : f ≤ log m - 1 + (1+log m)/m) :
    f ≤ log K - 1 - (K-m)/K + exp 2 * ((1+log K)/K) := by
  have a : 0 < m := by linarith
  have b : 0 < K := by linarith
  have c := log_nonneg (hm.trans hK)
  have u := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at u
  rw [sub_div,div_self b.ne']
  rcases le_total (log m) (log K-2) with l|l
  · linarith [div_pos a b,show 0 < exp 2 * ((1+log K)/K) by positivity]
  · have g : K ≤ exp 2 * m := by
      rw [← div_le_iff₀ a,← Real.log_le_iff_le_exp (div_pos b a),log_div b.ne' a.ne']
      linarith
    have e : (1+log m)/m ≤ exp 2 * ((1+log K)/K) := by
      rw [← mul_div_assoc,div_le_div_iff₀ a b]
      nlinarith [mul_le_mul_of_nonneg_left g (show 0 ≤ 1+log K by linarith),
        mul_le_mul_of_nonneg_right (Real.log_le_log a hK) b.le]
    linarith

variable {V C : Type} [Fintype V] [Fintype C]

/-- Sum the penalty in both directions, before taking the bound on the rank error. -/
theorem incidence (A : V → V → ℝ) (δ : V → C → ℝ) (s : V → ℝ) (k Q : ℝ)
    (row : ∀ i, ∑ c, δ i c = s i) (deg : ∀ j, ∑ i, A i j = Q - s j) :
    (∑ i, ∑ j, A i j * ∑ c, (k-δ i c)*δ j c) =
      k*(Q*(∑ j, s j) - ∑ j, s j^2) - ∑ i, ∑ j, A i j * ∑ c, δ i c * δ j c := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,row]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul,deg,sub_mul]
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl;intros;ring

theorem penalty (Q k S L P e : ℝ) (hq : 0 < Q) (hk : 0 < k)
    (hl : 0 ≤ L) (hp : 0 ≤ P) (he : 0 ≤ e) :
    S/2 - L/(2*Q) - P/(k*Q) - e*S/2 ≤
      ((1-e)/(2*k*Q)) * (k*(Q*S-L)-2*P) := by
  rw [← sub_nonneg]
  have h : 0 ≤ e*(k*L+2*P)/(2*k*Q) := by positivity
  convert h using 1
  field_simp; ring

theorem cancel (q k s : ℝ) (hq : 0 < q) (hk : 0 < k) :
    -(s/2)*log (k*q) - s/2*log (k/exp 1) + s*log k - s/2 = -(s/2)*log q := by
  rw [Real.log_mul hk.ne' hq.ne',Real.log_div hk.ne' (exp_pos _).ne',Real.log_exp]
  ring
end Palette
