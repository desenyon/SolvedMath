module
public import M.Warp

@[expose] public section
noncomputable section
namespace Modulus
open MeasureTheory Real Filter Set Topology

def expMean (f : ℝ → ℝ) := ∫ t in Ioi 0, f t * exp (-t)

theorem lin_exp_zero : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

theorem expMean_split {f g h : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 < b)
    (hg : ∀ t ∈ Icc 0 b, HasDerivAt g (f t * exp (-t)) t)
    (hh : ∀ t ∈ Ici b, HasDerivAt h (f t * exp (-t)) t)
    (hn : ∀ t ∈ Ioi b, 0 ≤ f t) (ht : Tendsto h atTop (𝓝 0)) :
    IntegrableOn (fun t => f t * exp (-t)) (Ioi 0) ∧ expMean f = g b - g 0 - h b := by
  have hp : ∀ t ∈ Ioi b, 0 ≤ f t * exp (-t) := fun t he => mul_nonneg (hn t he) (exp_pos _).le
  have hi := integrableOn_Ioi_deriv_of_nonneg' hh hp ht
  have hc : IntervalIntegrable (fun t => f t * exp (-t)) volume 0 b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hl : IntegrableOn (fun t => f t * exp (-t)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le]
    exact hc.1.union hi
  refine ⟨hl,?_⟩
  rw [expMean,← intervalIntegral.integral_interval_add_Ioi hl hi,
    integral_Ioi_of_hasDerivAt_of_nonneg' hh hp ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hb.le]; exact hg) hc]
  ring

theorem endExp (a : ℝ) : Tendsto (fun t : ℝ => -(a*(1+t)*exp (-t))) atTop (𝓝 0) := by
  have h := ((tendsto_exp_neg_atTop_nhds_zero.add lin_exp_zero).const_mul a).neg
  simp only [add_zero,mul_zero,neg_zero] at h
  convert h using 1
  ext t; ring

theorem warp_mean {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => warp x t * exp (-t)) (Ioi 0) ∧ expMean (warp x) = 1 := by
  let g := fun t : ℝ => -exp (-t/(1+x))
  let h := fun t : ℝ => -(warpSlope x*(1+t)*exp (-t))
  have hg : ∀ t ∈ Icc 0 (1/x), HasDerivAt g (warp x t * exp (-t)) t := by
    intro t ht
    rw [warp_left ht.2,rise,div_mul_eq_mul_div,←exp_add,
      show x/(1+x)*t + -t = -t/(1+x) by field_simp; ring]
    convert (((hasDerivAt_id' t).neg.div_const (1+x)).exp).neg using 1
    simp only [Pi.neg_apply]; ring
  have hh : ∀ t ∈ Ici (1/x), HasDerivAt h (warp x t * exp (-t)) t := by
    intro t ht
    rw [warp_right hx ht]
    convert ((((hasDerivAt_id' t).const_add 1).const_mul (warpSlope x)).mul
      (hasDerivAt_id' t).neg.exp).neg using 1
    simp only [Pi.neg_apply]; ring
  obtain ⟨hi,he⟩ := expMean_split (warp_cont hx) (by positivity) hg hh
    (fun t _ => (warp_pos hx t).le) (endExp _)
  refine ⟨hi,he.trans ?_⟩
  have e : warpSlope x*(1+1/x)*exp (-(1/x)) = exp (-(1/x)/(1+x)) := by
    unfold warpSlope rise
    rw [show x * (exp (x/(1+x)*(1/x))/(1+x)) * (1+1/x) = exp (x/(1+x)*(1/x)) by
      field_simp; ring,←exp_add]
    congr 1; field_simp; ring
  simp [h,g,e,-one_div]

theorem id_mean : IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi 0) ∧ expMean id = 1 := by
  let h := fun t : ℝ => -(1*(1+t)*exp (-t))
  have hh : ∀ t ∈ Ici 0, HasDerivAt h (t * exp (-t)) t := by
    intro t _
    convert ((((hasDerivAt_id' t).const_add 1).const_mul (1:ℝ)).mul
      (hasDerivAt_id' t).neg.exp).neg using 1
    simp only [Pi.neg_apply]; ring
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ t * exp (-t) := fun t ht => mul_nonneg (le_of_lt ht) (exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hh hn (endExp 1),?_⟩
  simpa [h,expMean] using integral_Ioi_of_hasDerivAt_of_nonneg' hh hn (endExp 1)

end Modulus
