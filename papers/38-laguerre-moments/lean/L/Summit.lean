module
public import L.Meridian
@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

def summit (a : ℝ) := 4 / dslope sinh 0 (a/2) ^ 2

theorem gap_half (a : ℝ) : gap a 0 = 2*sinh (a/2)^2 := by
  have h := cosh_two_mul (a/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [gap,cos_zero,h]
  linarith [cosh_sq_sub_sinh_sq (a/2)]

theorem slope_hyp_pos (x : ℝ) : 0 < dslope sinh 0 x := by
  by_cases hx : x = 0
  · simp [hx,dslope_same]
  rw [dslope_of_ne _ hx,slope_def_field,sinh_zero,sub_zero,sub_zero]
  rcases lt_or_gt_of_ne hx with h|h
  · exact div_pos_of_neg_of_neg (sinh_neg_iff.mpr h) h
  exact div_pos (sinh_pos_iff.mpr h) h

theorem summit_ct : Continuous summit := by
  have h : Continuous (dslope sinh 0) := by
    rw [←continuousOn_univ,continuousOn_dslope (by simp)]
    exact ⟨continuous_sinh.continuousOn,differentiable_sinh _⟩
  exact continuous_const.div ((h.comp (continuous_id'.div_const 2)).pow _) (fun _ =>
    pow_ne_zero _ (slope_hyp_pos _).ne')

@[simp] theorem summit_zero : summit 0 = 4 := by simp [summit,dslope_same]

theorem summit_cap {a : ℝ} (h : a ≠ 0) : summit a = cap a 0 := by
  rw [summit,dslope_of_ne _ (div_ne_zero h two_ne_zero),slope_def_field,sinh_zero,sub_zero,
    sub_zero,cap,sinc_zero,gap_half,div_pow,div_div_eq_mul_div]
  ring

@[simp] theorem summit_neg (a : ℝ) : summit (-a) = summit a := by
  by_cases h : a = 0
  · simp [h]
  rw [summit_cap (neg_ne_zero.mpr h),cap_neg,summit_cap h]

theorem summit_dec : StrictAntiOn summit (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) summit_ct.continuousOn ?_
  rw [interior_Ici]
  intro a ha
  have h : 0 < a := ha
  have hd : HasDerivAt summit ((2*(2*a)*gap a 0 - 2*a^2*sinh a)/gap a 0^2) a := by
    have h₁ : HasDerivAt (fun t : ℝ => 2*t^2) (2*(2*a)) a := by
      simpa using! (((hasDerivAt_id' a).pow 2).const_mul 2)
    have h₂ : HasDerivAt (fun t => gap t 0) (sinh a) a := (hasDerivAt_cosh a).sub_const _
    apply (h₁.div h₂ (gap_axis h.ne').ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [summit_cap ht.ne',cap]
  rw [hd.deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (gap_axis h.ne') _)
  rw [gap,cos_zero]
  nlinarith [mul_lt_mul_of_pos_left (hyper_strict h) h]

theorem summit_small {s : ℝ} (hs : 0 < s) : ∃ a : ℝ, 0 < a ∧ summit a < s := by
  let a := 10 + 16/s
  have he : 16/s < a := by unfold a;linarith
  have ha : 10 < a := by unfold a;linarith [div_pos (by norm_num : (0:ℝ)<16) hs]
  have h : 0 < a := by linarith
  refine ⟨2*a,by positivity,?_⟩
  have h₁ : a^2/2 < sinh a := by
    have ht := gap_lower (b:=0) h
    rw [gap,cos_zero] at ht
    linarith [cosh_sub_sinh a,exp_le_one_iff.mpr (neg_nonpos.mpr h.le)]
  rw [summit_cap (by positivity : 2*a ≠ 0),cap,gap_half,mul_div_cancel_left₀ a two_ne_zero,
    sinc_zero,mul_one,zero_pow (by decide : 2 ≠ 0),add_zero,div_lt_iff₀ (by nlinarith)]
  have hl := (div_lt_iff₀ hs).mp he
  nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0)) hs,
    mul_lt_mul_of_pos_left hl (pow_pos h 3),mul_lt_mul_of_pos_left ha (pow_pos h 2)]
end Lag
