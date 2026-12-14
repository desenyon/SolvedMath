import Frontiers.Phase
/-! Uniform constants for the multicolor estimate. Only q enters the
error term. No estimate in this file depends on graph order. -/
noncomputable section
namespace Ice
open Real

def lead (q : ℝ) := (q-1)*binaryL - (q-2)/2 * log q
def coarse (q : ℝ) := 1 + |lead q| + 16*(q-1)^2
def allowance (q : ℝ) :=
  coarse q * (1+64*coarse q) + 4*(q-1)^2 + 4096*(q-1)

lemma coarse_ge (q : ℝ) : 1 ≤ coarse q := by unfold coarse;linarith [abs_nonneg (lead q),sq_nonneg (q-1)]
lemma allowance_ge {q : ℝ} (h : 1 ≤ q) : 0 ≤ allowance q := by
  have := coarse_ge q
  unfold allowance
  nlinarith [sq_nonneg (coarse q),sq_nonneg (q-1)]

lemma coarse_case {q t : ℝ} (hq : 1 ≤ q) (ht : 0 < t) :
    1/32 - t/32 ≤ logCost (lead q) (q-1) (allowance q) t := by
  have z := log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [log_sqrt ht.le] at z
  have b : (q-1)/2 * log t ≤ t/64 + 16*(q-1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hq),
      sq_nonneg (√t - 32*(q-1)),Real.sq_sqrt ht.le,hq]
  have k : coarse q - t/64 ≤ allowance q / (1+t) := by
    have hp := coarse_ge q
    by_cases e : t ≥ 64*coarse q
    · exact (show coarse q-t/64 ≤ 0 by linarith).trans (div_nonneg (allowance_ge hq) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    unfold allowance
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge e) (show 0 ≤ coarse q by linarith),
      sq_nonneg (q-1),sq_nonneg t]
  unfold logCost
  unfold coarse at k
  linarith [neg_le_abs (lead q)]

lemma near_case {q t a : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    -t*a^2/8 + phaseLog q (t*(1-a)) ≤ logCost (lead q) (q-1) (allowance q) t := by
  have u : 0 < 1-a := by linarith
  have p : 0 < t := by linarith
  have l : -log (1-a) ≤ 2*a := by
    have e := one_sub_inv_le_log_of_pos u
    rw [← one_div] at e
    have c : 1/(1-a) ≤ 1+2*a := by rw [div_le_iff₀ u];nlinarith
    linarith
  have g : -t*a^2/8 - (q-1)/2*log (1-a) ≤ 4*(q-1)^2/(1+t) := by
    have s : -t*a^2/8 + (q-1)*a ≤ 2*(q-1)^2/t := by
      rw [le_div_iff₀ p];nlinarith only [sq_nonneg (t*a-4*(q-1))]
    have e : 2*(q-1)^2/t ≤ 4*(q-1)^2/(1+t) := by
      rw [div_le_div_iff₀ p (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (q-1))]
    linarith only [s,e,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hq)]
  have e : 2048*(q-1)/(1+t*(1-a)) ≤ 4096*(q-1)/(1+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k : 1+t ≤ 2*(1+t*(1-a)) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr hq)]
  have z := coarse_ge q
  have k : 0 ≤ coarse q * (1+64*coarse q)/(1+t) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  rw [phaseLog,log_mul p.ne' u.ne',logCost,allowance,add_div,add_div]
  unfold lead
  linarith only [g,e,k]

def multiL (q : ℝ) := q/2*log q - (q-1)/2 * log (2*π)
def multiB (q : ℝ) := allowance q / (2/q)^2
lemma multiB_nn {q : ℝ} (hq : 2 ≤ q) : 0 ≤ multiB q :=
  div_nonneg (allowance_ge (by linarith)) (sq_nonneg _)

lemma rescale_site {q p : ℝ} (hq : 2 ≤ q) (hp : 0 < p) :
    logCost (lead q) (q-1) (allowance q) (p*(2/q)^2) ≤
      logCost (multiL q) (q-1) (multiB q) p := by
  have qp : 0 < q := by linarith
  have b : allowance q / (1 + p*(2/q)^2) ≤ multiB q / (1+p) := by
    rw [multiB,← div_mul_eq_div_div]
    apply div_le_div_of_nonneg_left (allowance_ge (by linarith)) (by positivity)
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2/q) ((div_le_one qp).mpr hq) 2]
  rw [logCost,logCost,log_mul hp.ne' (by positivity),log_pow,lead,binaryL,multiL,
    log_div (by norm_num : (2:ℝ) ≠ 0) pi_pos.ne',log_div (by norm_num) qp.ne',
    log_mul (by norm_num) pi_pos.ne']
  push_cast;linarith only [b]
end Ice
