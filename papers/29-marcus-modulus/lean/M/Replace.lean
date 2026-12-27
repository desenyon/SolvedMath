module
public import M.Radial
public import M.Supports

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Set Metric

variable {x : ℝ}

theorem warpSlope_le (hx : 0 < x) : warpSlope x ≤ 1 := by
  have e := add_one_le_exp (-(x/(1+x)*(1/x)))
  rw [exp_neg] at e
  have h : x/(1+x) ≤ (exp (x/(1+x)*(1/x)))⁻¹ := by
    apply le_trans _ e
    field_simp; linarith
  unfold warpSlope rise
  field_simp at h ⊢
  linarith

theorem warp_cross (hx : 0 < x) : ∃ t : ℝ, 0 < t ∧ warp x t = t := by
  have h : warp x (1/x) ≤ 1/x := by
    rw [warp_right hx le_rfl]
    exact mul_le_of_le_one_left (by positivity) (warpSlope_le hx)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show 0 ≤ 1/x by positivity)
    (continuous_id.sub (warp_cont hx)).continuousOn
    (show (0:ℝ) ∈ Icc (id 0 - warp x 0) (id (1/x) - warp x (1/x)) from
      ⟨sub_nonpos.mpr (warp_pos hx _).le,sub_nonneg.mpr h⟩)
  have he : warp x t = t := (sub_eq_zero.mp ht).symm
  exact ⟨t,(warp_pos hx t).trans_eq he,he⟩

theorem crossing_average (hx : 0 < x) {F : ℂ → ℝ} (hf : Supported F)
    {t : ℝ} (ht : 0 < t) (he : warp x t = t) (r : ℝ) (hr : 0 < r) :
    0 ≤ (r^2-warp x (r^2)) * (circleAverage F 0 r - circleAverage F 0 √t) := by
  rcases le_total (r^2) t with h|h
  · have hh := warp_ratio hx h (sq_nonneg _)
    rw [he,mul_comm t] at hh
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((mul_le_mul_iff_left₀ ht).mp hh))
      (sub_nonpos.mpr (hf.monotone hr.le (sqrt_nonneg _) ((le_sqrt hr.le ht.le).mpr h)))
  have hh := warp_ratio hx h ht.le
  rw [he,mul_comm t] at hh
  exact mul_nonneg (sub_nonneg.mpr ((mul_le_mul_iff_left₀ ht).mp hh))
    (sub_nonneg.mpr (hf.monotone (sqrt_nonneg _) hr.le (sqrt_le_iff.mpr ⟨hr.le,h⟩)))

theorem circular_replace (hx : 0 < x) {F : ℂ → ℝ} (hf : Supported F)
    (hi : Integrable (fun z => ‖z‖^2 * F z) circular)
    (hj : Integrable (fun z => warp x (‖z‖^2) * F z) circular) :
    (∫ z, warp x (‖z‖^2) * F z ∂circular) ≤ ∫ z, ‖z‖^2 * F z ∂circular := by
  obtain ⟨t,ht,he⟩ := warp_cross hx
  let c := circleAverage F 0 √t
  have hw : (∫ z : ℂ, warp x (‖z‖^2) ∂circular) = 1 :=
    (radial_integral (warp x)).trans (warp_mean hx).2
  have hu : Integrable (fun z : ℂ => warp x (‖z‖^2)) circular := by
    by_contra hn
    rw [integral_undef hn] at hw
    exact zero_ne_one hw
  have hd : 0 ≤ ∫ z, (‖z‖^2 - warp x (‖z‖^2)) * (F z - c) ∂circular := by
    apply circular_nonneg
    intro r hr
    have e : circleAverage (fun z => (‖z‖^2 - warp x (‖z‖^2)) * (F z - c)) 0 r =
        circleAverage (fun z => (r^2 - warp x (r^2)) • (F z - c)) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      have eq : ‖z‖ = r := by simpa [mem_sphere,abs_of_pos hr] using hz
      dsimp only; rw [eq,smul_eq_mul]
    rw [e,circleAverage_fun_smul,circleAverage_fun_sub
      (ContinuousOn.circleIntegrable' hf.1.continuousOn)
      (ContinuousOn.circleIntegrable' continuousOn_const),circleAverage_const,smul_eq_mul]
    exact crossing_average hx hf ht he r hr
  simp_rw [mul_sub,sub_mul] at hd
  rw [integral_sub (hi.sub' hj) (((circular_pow 2).mul_const c).sub' (hu.mul_const c)),
    integral_sub hi hj,integral_sub ((circular_pow 2).mul_const c) (hu.mul_const c),
    integral_mul_const,integral_mul_const,hw,
    show (∫ z : ℂ, ‖z‖^2 ∂circular) = 1 by simpa using circular_even 1] at hd
  linarith

end Modulus
