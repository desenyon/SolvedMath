import Frontiers.Trim
import Mathlib.Data.Nat.Choose.Bounds
/-! Uniform control of the unbounded deficit range in the fixed-palette case. -/
noncomputable section
namespace Palette
open Ice Real Filter Topology

def baseLog (q Q : ℝ) := multiL q - (q-1)/2 * log Q
def scale (q Q : ℕ) :=
  (√(q:ℝ))^Q * (term q (peak q) * exp (baseLog q Q))

variable {q : ℕ}
lemma cq_pos (hq : 2 ≤ (q:ℝ)) : 0 < cq q := by
  unfold cq;linarith [multiB_nn hq]

lemma geometric (hq : 2 ≤ q) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, (2*(s:ℝ))^q * (2*(s:ℝ))^q / (√(q:ℝ))^s * exp A ≤ term q (peak q) := by
  have h : 1 < √(q:ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num;exact_mod_cast hq)
  have a := (tendsto_pow_const_div_const_pow_of_one_lt (q+q) h).const_mul
    ((2:ℝ)^(q+q) * exp A)
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (term_pos hq (peak q)))] with s hs
  change (2:ℝ)^(q+q) * exp A * ((s:ℝ)^(q+q) / (√(q:ℝ))^s) < _ at hs
  rw [← pow_add,mul_pow]
  exact le_trans (by apply le_of_eq;ring) hs.le

lemma scale_large (hq : 2 ≤ q) : ∀ᶠ Q in atTop, 1 ≤ scale q Q := by
  have p : 0 < q := by omega
  filter_upwards [geometric hq (-multiL q),eventually_ge_atTop 1] with Q h hQ
  have l : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have u : 0 < (Q:ℝ) := by linarith
  have b : exp (((q:ℝ)-1)/2 * log Q) ≤ (2*(Q:ℝ))^q * (2*(Q:ℝ))^q := by
    refine le_trans (b:=(Q:ℝ)^(q+q)) ?_ ?_
    · rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(show 0 ≤ (q:ℝ) by positivity)]) (log_nonneg l)
    rw [← pow_add];exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold scale
  refine le_trans (b:=(√(q:ℝ))^Q *
    (exp (((q:ℝ)-1)/2 * log Q) / (√(q:ℝ))^Q * exp (-multiL q) * exp (baseLog q Q))) ?_ ?_
  · rw [baseLog,exp_sub,exp_neg];apply le_of_eq;field_simp;ring
  gcongr
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b (by positivity))
    (exp_pos _).le).trans h

lemma coarse_site {s d : ℕ} (hq : 2 ≤ (q:ℝ)) (hs : q ≤ s) (hd : 1 ≤ d) :
    exp (siteLog q d - baseLog q ((d:ℝ)+s)) ≤
      (2*(s:ℝ))^q * exp ((q:ℝ)-1 + cq q) := by
  have l : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have p : 0 < (d:ℝ) := by linarith
  have u : (q:ℝ) ≤ s := by exact_mod_cast hs
  have v : 0 < (s:ℝ) := by linarith
  have e : log ((d:ℝ)+s) ≤ log (2*s) + log d := by
    rw [← log_mul (by positivity) p.ne']
    apply log_le_log (by positivity)
    nlinarith
  have b : (((q:ℝ)-1)*log d + cq q)/d ≤ (q:ℝ)-1 + cq q := by
    rw [div_le_iff₀ p]
    nlinarith [log_le_sub_one_of_pos p,cq_pos hq]
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  unfold siteLog baseLog
  nlinarith [log_nonneg (show 1 ≤ 2*(s:ℝ) by linarith)]

theorem large_deficit (hq : 2 ≤ q) : ∀ᶠ s : ℕ in atTop, ∀ d : ℕ, 0 < d →
    localBound q (d+s) d ≤ scale q (d+s) := by
  have h : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  filter_upwards [geometric hq ((q:ℝ)-1 + cq q),eventually_ge_atTop q] with s a hs
  intro d hd
  have b : ((q+s-1).choose s:ℝ) ≤ (2*(s:ℝ))^q := by
    rw [Nat.choose_symm_of_eq_add (show q+s-1=s+(q-1) by omega)]
    exact_mod_cast (Nat.choose_le_pow (q+s-1) (q-1)).trans
      ((Nat.pow_le_pow_left (show q+s-1 ≤ 2*s by omega) _).trans
        (Nat.pow_le_pow_right (show 0 < 2*s by omega) (Nat.sub_le q 1)))
  have c := coarse_site h hs hd
  rw [localBound,scale,Nat.add_sub_cancel_left,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← div_le_iff₀ (exp_pos _),mul_div_assoc,← exp_sub,Nat.cast_add]
  apply le_trans _ a
  unfold term
  have t := mul_le_mul (div_le_div_of_nonneg_right b
    (by positivity : 0 ≤ (√(q:ℝ))^s)) c (exp_pos _).le (by positivity)
  exact t.trans (by apply le_of_eq;ring)
end Palette
