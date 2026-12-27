module
public import L.Strip
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

theorem real_graph {a : ℝ → ℝ} {b : ℝ} {f : ℂ → ℂ} {v : ℂ}
    (hc : ContinuousAt a b) (hf : HasDerivAt f v (posZ (a b) b)) (hv : v.im ≠ 0)
    (he : ∀ᶠ t in 𝓝 b, (f (posZ (a t) t)).im = 0) :
    HasDerivAt a (-v.re/v.im) b := by
  let z := fun t => posZ (a t) t
  have hn {t} (h : t ≠ b) : z t ≠ z b := by
    intro heq
    exact h (by simpa only [z,posZ_im] using congrArg Complex.im heq)
  have ht : Tendsto z (𝓝[≠] b) (𝓝[≠] (z b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ContinuousAt.continuousWithinAt (show ContinuousAt z b by unfold z posZ;fun_prop),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht;exact hn ht
  let D := fun t => slope f (z b) (z t)
  have hD : Tendsto D (𝓝[≠] b) (𝓝 v) := hf.tendsto_slope.comp ht
  have hr := (continuous_re.tendsto v).comp hD
  have hi := (continuous_im.tendsto v).comp hD
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hr.neg.div hi hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,hi.eventually_ne hv]
    with t ht he' hd
  have hb : t ≠ b := ht
  have e : D t * (z t - z b) = f (z t) - f (z b) := by
    rw [show D t = _ from slope_def_field f (z b) (z t),div_mul_cancel₀ _ (sub_ne_zero.mpr (hn hb))]
  have hh := congrArg Complex.im e
  simp only [mul_im,sub_re,sub_im,z,posZ_im,posZ_re,he',he.self_of_nhds,sub_zero] at hh
  change -(D t).re / (D t).im = slope a b t
  change (D t).im ≠ 0 at hd
  rw [slope_def_field,div_eq_div_iff hd (sub_ne_zero.mpr hb)]
  linarith

def rim (p b : ℝ) := posZ (meridian p b) b
def velocity (p b : ℝ) := deriv (surface p) (rim p b)
def bend (p b : ℝ) := -(velocity p b).re / (velocity p b).im

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
include hp hb
theorem rim_eq : surface p (rim p b) = ↑(cap (meridian p b) b) := by
  rw [rim,surface_eq _ _ hb,meridian_eq hp (Ioo_subset_Icc_self hb),sub_self,mul_zero,add_zero]

omit hp in
theorem velocity_pos (p : ℝ) : 0 < (velocity p b).im := by
  rw [velocity,rim,surface_im _ _ hb]
  exact mul_pos (mul_pos (by norm_num) hb.1) (rateA_pos _ (Ioo_subset_Ioc_self hb))

theorem meridian_deriv : HasDerivAt (meridian p) (bend p b) b := by
  have hc := (meridian_ct hp).continuousAt (Icc_mem_nhds hb.1 hb.2)
  refine real_graph (f:=surface p) hc (surface_diff _ _ hb).hasDerivAt (velocity_pos hb p).ne' ?_
  filter_upwards [Ioo_mem_nhds hb.1 hb.2] with t ht
  change (surface p (rim p t)).im = 0
  rw [rim_eq hp ht,ofReal_im]

theorem rim_deriv : HasDerivAt (rim p) ((bend p b:ℂ) + I) b := by
  simpa only [ofReal_one,one_mul] using!
    (meridian_deriv hp hb).ofReal_comp.add ((hasDerivAt_id' b).ofReal_comp.mul_const I)

theorem descent : ∃ c : ℝ, c < 0 ∧ HasDerivAt (fun t => cap (meridian p t) t) c b := by
  have hh : HasDerivAt (surface p) (velocity p b) (rim p b) :=
    (surface_diff p _ hb).hasDerivAt
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt b (hh.scomp b (rim_deriv hp hb))
  rw [smul_eq_mul] at hd
  refine ⟨_,?_,hd.congr_of_eventuallyEq ?_⟩
  · change ((↑(bend p b) + I)*velocity p b).re < 0
    rw [bend,mul_re,add_re,add_im,I_re,I_im,ofReal_re,ofReal_im,add_zero,zero_add,one_mul,
      div_mul_eq_mul_div]
    have hi := velocity_pos hb p
    apply sub_neg.mpr
    rw [div_lt_iff₀ hi]
    nlinarith [sq_nonneg (velocity p b).re]
  · filter_upwards [Ioo_mem_nhds hb.1 hb.2] with t ht
    change _ = (surface p (rim p t)).re
    rw [rim_eq hp ht,ofReal_re]
end Lag
