import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from the graph library of SolvedMath, commit f21b989. See SOURCES.md. -/
/-! Two explicit inequalities from the Wallis proof of Stirling's formula. -/
noncomputable section
namespace Cube
open Real Filter Topology Stirling
open scoped Nat

def regularized (n : ℕ) := log (stirlingSeq (n+1)) - 1 / ((n:ℝ)+1)
lemma reg_mono : Monotone regularized := by
  apply monotone_nat_of_le_succ
  intro n
  have h := log_stirlingSeq_sdiff_le (n+1)
  have e : 1/(12*((n:ℝ)+1)*((n:ℝ)+1+1)) ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(show 0 ≤ (n:ℝ) by positivity)]
  push_cast at h
  unfold regularized
  push_cast
  linarith

lemma stirling_error {k : ℕ} (hk : 0 < k) :
    log (√π) ≤ log (stirlingSeq k) ∧ log (stirlingSeq k) ≤ log (√π) + 1/k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : Tendsto (fun i : ℕ => log (stirlingSeq (i+1))) atTop (𝓝 (log (√π))) :=
    (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log (by positivity)
  have v : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  have a : Tendsto regularized atTop (𝓝 (log (√π))) := by unfold regularized; simpa only [sub_zero,Nat.cast_add,Nat.cast_one] using h.sub v
  constructor
  · exact le_of_tendsto h ((eventually_ge_atTop n).mono (fun _ e => log_stirlingSeq'_antitone e))
  have b := ge_of_tendsto a ((eventually_ge_atTop n).mono (fun _ e => reg_mono e))
  unfold regularized at b
  push_cast;linarith

def center (q k : ℕ) :=
  ((k*q)!:ℝ) / (((k !:ℝ)^q) * (√(q:ℝ))^(k*q))
lemma center_pos {q k : ℕ} (hq : 0 < q) : 0 < center q k := by unfold center;positivity
lemma retained {k s : ℕ} (hk : 0 < k) (hs : 2*s ≤ k) :
    -2*(s:ℝ)^2/k ≤ log ((((k:ℝ)-s)/k)^s) := by
  have a : 2*(s:ℝ) ≤ k := by exact_mod_cast hs
  have p : 0 < (k:ℝ) := by positivity
  have u : 0 < (k:ℝ)-s := by linarith
  have v : -2*(s:ℝ)/k ≤ 1 - (((k:ℝ)-s)/k)⁻¹ := by
    rw [inv_div,le_sub_comm,div_le_iff₀ u]
    field_simp
    nlinarith [(show 0 ≤ (s:ℝ) by positivity)]
  rw [log_pow,show -2*(s:ℝ)^2/k = (s:ℝ)*(-2*s/k) by ring]
  exact mul_le_mul_of_nonneg_left (v.trans (one_sub_inv_le_log_of_pos (by positivity))) (by positivity)
end Cube
