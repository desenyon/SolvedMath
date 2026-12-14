import Frontiers.Fixed
import Mathlib.Analysis.SpecialFunctions.Stirling
/-! Two explicit inequalities from the Wallis proof of Stirling's formula. -/
noncomputable section
namespace Cube
open Real Filter Topology Stirling
open scoped Nat

def regularized (n : ℕ) := log (stirlingSeq (n+1)) - 1 / ((n:ℝ)+1)
lemma reg_mono : Monotone regularized := by
  apply monotone_nat_of_le_succ
  intro n
  have h := log_stirlingSeq_sub_log_stirlingSeq_succ n
  have e : 1/(4*((n:ℝ)+1)^2) ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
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
  have a : Tendsto regularized atTop (𝓝 (log (√π))) := by simpa only [sub_zero] using h.sub v
  constructor
  · exact le_of_tendsto h ((eventually_ge_atTop n).mono (fun _ e => log_stirlingSeq'_antitone e))
  have b := ge_of_tendsto a ((eventually_ge_atTop n).mono (fun _ e => reg_mono e))
  unfold regularized at b
  push_cast;linarith

def center (q k : ℕ) :=
  ((k*q)!:ℝ) / (((k !:ℝ)^q) * (√(q:ℝ))^(k*q))
lemma center_pos {q k : ℕ} (hq : 0 < q) : 0 < center q k := by unfold center;positivity

lemma center_log {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    log (center q k) =
      log ((√(q:ℝ))^(k*q)) + Palette.baseLog q (k*q:ℕ) +
        (log (stirlingSeq (k*q)) - log (√π)) - q * (log (stirlingSeq k) - log (√π)) := by
  have p : 0 < (q:ℝ) := by positivity
  have a : 0 < (k:ℝ) := by positivity
  rw [center,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_sqrt p.le,Palette.baseLog,Ice.multiL,
    log_stirlingSeq_formula,log_stirlingSeq_formula,log_sqrt Real.pi_pos.le]
  simp only [Nat.cast_mul,log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne',
    log_div (by positivity : (k:ℝ)*q ≠ 0) (exp_pos _).ne',log_div a.ne' (exp_pos _).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) a.ne',log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by positivity : (k:ℝ)*q ≠ 0),log_mul a.ne' p.ne',log_exp]
  ring
end Cube
