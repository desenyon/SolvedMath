import Many.Colors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Many
open Real Filter Topology

def L (q : ℕ) := 1 + log (q:ℝ)
def tilt (q : ℕ) := exp 2 / √(q:ℝ)
def w (q : ℕ) := exp (tilt q * L q) / √(q:ℝ)
def bias (q i : ℕ) := (1/2 - tilt q) * (log ((i:ℝ)+1) - log ((q:ℝ)+1))

lemma Lge {q : ℕ} (hq : 1 ≤ q) : 1 ≤ L q :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hq))

lemma Lshift {q : ℕ} (hq : 1 ≤ q) : log ((q:ℝ)+1) ≤ L q := by
  have p : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have z := log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  have a := log_le_log (by positivity : 0 < (q:ℝ)+1) (show (q:ℝ)+1 ≤ 2*q by linarith)
  rw [log_mul (by norm_num) (by linarith)] at a
  unfold L
  linarith

lemma decay : Tendsto (fun q : ℕ => L q ^ 2 / √(q:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have m : Tendsto (fun q : ℕ => log (q:ℝ)^2 / √(q:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_ofNat,Real.sqrt_eq_rpow] using
      h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have z := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=(0:ℝ))) (by simpa using m.const_mul 4) ?_ ?_
  · exact Eventually.of_forall fun i => by positivity
  filter_upwards [z] with q hq
  change 1 ≤ log (q:ℝ) at hq
  simp only [L,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

lemma inverse : Tendsto (fun q : ℕ => 1 / √(q:ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Pi.inv_def, Function.comp_def] using
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop

lemma tilting : Tendsto tilt atTop (𝓝 0) := by
  unfold tilt; simpa [div_eq_mul_inv] using inverse.const_mul (exp 2)

lemma smallTilt : Tendsto (fun q => tilt q * L q) atTop (𝓝 0) := by
  have u : Tendsto (fun q : ℕ => exp 2 * (L q ^2 / √(q:ℝ))) atTop (𝓝 0) := by
    simpa using decay.const_mul (exp 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    exact mul_nonneg (by unfold tilt;positivity) (by linarith [Lge hq])
  filter_upwards [eventually_ge_atTop 1] with q hq
  unfold tilt
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith [Lge hq]) (exp_pos _).le) (by positivity)

lemma sparse : Tendsto w atTop (𝓝 0) := by
  unfold w; simpa [div_eq_mul_inv] using smallTilt.rexp.mul inverse

lemma w_bound {q : ℕ} (hq : 1 ≤ q) (h : tilt q * L q ≤ 1) :
    exp 1 * w q ≤ tilt q := by
  unfold tilt at h
  unfold w tilt
  rw [← mul_div_assoc,← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)

lemma schedule (k : ℕ) : ∀ᶠ q : ℕ in atTop, Schedule k q (w q) (bias q) := by
  have g : Tendsto (fun q => (R k * w q)^2) atTop (𝓝 0) := by
    simpa using (sparse.const_mul (R k)).pow 2
  filter_upwards [eventually_ge_atTop 1,g.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tilting.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    smallTilt.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with q hq dilute t s
  change tilt q ≤ 1/2 at t
  change tilt q * L q ≤ 1 at s
  have b : 0 ≤ 1/2 - tilt q := by linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  refine ⟨by simp [bias],dilute,?_,?_,?_⟩
  · intro j hj
    have u := log_le_log (by positivity : 0 < (j:ℝ)+1)
      (show (j:ℝ)+1 ≤ (q:ℝ)+1 by exact_mod_cast Nat.add_le_add_right hj.le 1)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos b (sub_nonpos.mpr u)).trans
      (div_nonneg (log_nonneg (by simp)) (by norm_num)))
  · intro j _
    unfold w
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
      log_div (exp_pos _).ne' (by positivity),log_exp,log_sqrt qp.le]
    have p := log_le_log qp (show (q:ℝ) ≤ q+1 by linarith)
    have ht : 0 ≤ tilt q := by unfold tilt;positivity
    have d := log_nonneg (by simp : (1:ℝ) ≤ (j:ℝ)+1)
    unfold activity bias
    linarith [mul_le_mul_of_nonneg_left (Lshift hq) ht,mul_nonneg ht d]
  · intro j _
    have u : 0 < (j:ℝ)+1 := by positivity
    have v : 0 < (j:ℝ)+1+1 := by positivity
    have a := log_le_sub_one_of_pos (div_pos v u)
    rw [log_div v.ne' u.ne',add_div,div_self u.ne'] at a
    have m := mul_le_mul_of_nonneg_left a b
    unfold bias
    push_cast
    refine le_trans (b:=(1/2-tilt q)/((j:ℝ)+1)) ?_ (div_le_div_of_nonneg_right
      (sub_le_sub_left (w_bound hq s) _) u.le)
    simp only [div_eq_mul_inv] at m ⊢
    linarith only [m]
end Many
