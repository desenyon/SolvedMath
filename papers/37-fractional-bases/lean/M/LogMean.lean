module
public import M.ExpMean

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Set Filter Topology

def logWarp (x t : ℝ) := log (warp x ((1+x)*t))
def adjusted (x t : ℝ) := logWarp x t + log (1+x)
def scaleC (x : ℝ) := warpSlope x * (1+x)^2

variable {x t : ℝ}
theorem scaleC_pos (hx : 0 < x) : 0 < scaleC x := mul_pos (warpSlope_pos hx) (by positivity)

theorem adjLeft (hx : 0 < x) (ht : t ≤ beta x) : adjusted x t = x*t := by
  have h : (1+x)*t ≤ 1/x := by unfold beta at ht; field_simp at ht ⊢; linarith
  unfold adjusted logWarp
  rw [warp_left h,rise,log_div (exp_pos _).ne' (by positivity),log_exp,sub_add_cancel]
  field_simp

theorem adjRight (hx : 0 < x) (ht : beta x ≤ t) : adjusted x t = log (scaleC x*t) := by
  have h : 1/x ≤ (1+x)*t := by unfold beta at ht; field_simp at ht ⊢; linarith
  unfold adjusted logWarp
  rw [←log_mul (warp_pos hx _).ne' (by positivity),warp_right hx h,scaleC]
  congr 1; ring

theorem adjNN (hx : 0 < x) (ht : beta x ≤ t) : 0 ≤ log (scaleC x*t) := by
  have hp := scaleC_pos hx
  apply le_trans _ (log_le_log (mul_pos hp (beta_pos hx)) (mul_le_mul_of_nonneg_left ht hp.le))
  rw [←adjRight hx le_rfl,adjLeft hx le_rfl]
  exact mul_nonneg hx.le (beta_pos hx).le

theorem logEnd (hx : 0 < x) :
    Tendsto (fun t => -(log (scaleC x*t)*exp (-t))-tail t) atTop (𝓝 0) := by
  have h : Tendsto (fun t => log (scaleC x*t)*exp (-t)) atTop (𝓝 0) := by
    have hu := lin_exp_zero.const_mul (scaleC x)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_ge_atTop (beta x)] with t ht
      exact mul_nonneg (adjNN hx ht) (exp_pos _).le
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_trans (log_le_sub_one_of_pos (mul_pos (scaleC_pos hx) ht)) (by linarith)) (exp_pos _).le
  have h' : Tendsto tail atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_exp_neg_atTop_nhds_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using tail_nonneg ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact (tail_upper (zero_lt_one.trans_le ht)).trans (div_le_self (exp_pos _).le ht)
  simpa using h.neg.sub h'

theorem adjMean (hx : 0 < x) :
    IntegrableOn (fun t => adjusted x t * exp (-t)) (Ioi 0) ∧
      expMean (adjusted x) = x*(1-damp x) + tail (beta x) := by
  let g := fun t : ℝ => -(x*(1+t)*exp (-t))
  let h := fun t : ℝ => -(log (scaleC x*t)*exp (-t))-tail t
  have hg : ∀ t ∈ Icc 0 (beta x), HasDerivAt g (adjusted x t * exp (-t)) t := by
    intro t ht
    rw [adjLeft hx ht.2]
    convert ((((hasDerivAt_id' t).const_add 1).const_mul x).mul
      (hasDerivAt_id' t).neg.exp).neg using 1
    simp only [Pi.neg_apply]; ring
  have hh : ∀ t ∈ Ici (beta x), HasDerivAt h (adjusted x t * exp (-t)) t := by
    intro t ht
    have hp := (beta_pos hx).trans_le ht
    have hc := scaleC_pos hx
    rw [adjRight hx ht]
    convert (((((hasDerivAt_id' t).const_mul (scaleC x)).log
      (mul_pos hc hp).ne').mul (hasDerivAt_id' t).neg.exp).neg.sub (tail_deriv hp)) using 1
    simp only [Pi.neg_apply]; field_simp; ring
  have hco : Continuous (adjusted x) :=
    (((warp_cont hx).comp (continuous_const.mul continuous_id')).log
      (fun _ => (warp_pos hx _).ne')).add continuous_const
  obtain ⟨hi,he⟩ := expMean_split hco (beta_pos hx) hg hh (fun t ht => by
    rw [adjRight hx (le_of_lt ht)]; exact adjNN hx (le_of_lt ht)) (logEnd hx)
  refine ⟨hi, he.trans ?_⟩
  simp only [h,g,damp,←adjRight hx le_rfl,adjLeft hx le_rfl,neg_zero,exp_zero]
  ring

theorem logMean (hx : 0 < x) :
    IntegrableOn (fun t => logWarp x t * exp (-t)) (Ioi 0) ∧ expMean (logWarp x) = phi x := by
  obtain ⟨hi,he⟩ := adjMean hx
  have hc := (integrableOn_exp_neg_Ioi 0).const_mul (log (1+x))
  have e : (fun t => logWarp x t * exp (-t)) =
      (fun t => adjusted x t * exp (-t) - log (1+x)*exp (-t)) := by
    funext t; unfold adjusted; ring
  constructor
  · rw [e]; exact hi.sub hc
  rw [expMean,e,integral_sub hi hc,integral_const_mul,integral_exp_neg_Ioi_zero,← expMean,he,phi]
  ring

end Modulus
