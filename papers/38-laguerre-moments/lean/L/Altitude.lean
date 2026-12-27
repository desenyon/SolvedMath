module
public import L.Boundary
@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

def altitude (p b : ℝ) := if b = 0 then ceiling p else cap (meridian p b) b

@[simp] theorem altitude_zero (p : ℝ) : altitude p 0 = ceiling p := by simp [altitude]
@[simp] theorem altitude_pi (p : ℝ) : altitude p π = 0 := by
  simp [altitude,pi_pos.ne',cap,sinc_of_ne_zero]

theorem altitude_axis {b : ℝ} (hb : b ∈ Icc 0 π) :
    altitude 0 b = 4 * cos (b/2) / sinc (b/2) := by
  rcases hb.1.eq_or_lt with h|h
  · simp [←h,ceiling]
  have he : sin (b/2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hb.2])).ne'
  have hc := cos_two_mul' (b/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  have hd : gap 0 b = 2*sin (b/2)^2 := by
    rw [gap,cosh_zero,hc]
    linarith [sin_sq_add_cos_sq (b/2)]
  have hs := sin_two_mul (b/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hs
  rw [altitude,ite_eq_right h.ne',meridian_zero,cap,hd,sinc_of_ne_zero h.ne',hs,
    sinc_of_ne_zero (by positivity : b/2 ≠ 0)]
  field_simp
  ring

theorem altitude_cap {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (h : p ≠ 0) :
    altitude p b = cap (meridian p b) b := by
  unfold altitude
  split
  next he =>
    subst b
    apply summit_cap
    intro hz
    have eq := meridian_eq hp (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    rw [hz,absc_zero] at eq
    exact h eq.symm
  rfl

theorem altitude_ct {p : ℝ} (hp : p ∈ Ioo (-1) 1) :
    ContinuousOn (altitude p) (Icc 0 π) := by
  by_cases h : p = 0
  · subst p
    have hc : Continuous (fun b => sinc (b/2)) := continuous_sinc.comp (continuous_id'.div_const 2)
    have hd : ContinuousOn (fun b => 4*cos (b/2)/sinc (b/2)) (Icc 0 π) := by
      apply ContinuousOn.div (by fun_prop) hc.continuousOn
      intro b hb
      exact (sinc_pos (by rw [abs_of_nonneg (div_nonneg hb.1 (by norm_num))];linarith [pi_pos,hb.2])).ne'
    exact hd.congr (fun _ hb => altitude_axis hb)
  have hn (b : ℝ) (hb : b ∈ Icc 0 π) : gap (meridian p b) b ≠ 0 := by
    rcases hb.1.eq_or_lt with he|he
    · subst b
      apply (gap_axis _).ne'
      intro hz
      exact h (by rw [←meridian_eq hp hb,hz,absc_zero])
    exact (strip_gap_pos _ ⟨he,hb.2⟩).ne'
  have hc : ContinuousOn (fun b => cap (meridian p b) b) (Icc 0 π) := by
    have he := meridian_ct hp
    have hs := continuous_sinc
    unfold cap gap
    fun_prop (disch:=exact hn)
  exact hc.congr (fun _ _ => altitude_cap hp h)

theorem altitude_at {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π) :
    ContinuousAt (fun q => altitude q b) p := by
  have hm := meridian_at hp hb
  rcases hb.1.eq_or_lt with h|h
  · subst b
    simp only [altitude_zero,ceiling]
    exact summit_ct.continuousAt.comp hm
  simp only [altitude,ite_eq_right h.ne']
  unfold cap gap
  fun_prop (disch:=exact (strip_gap_pos _ ⟨h,hb.2⟩).ne')

theorem altitude_dec {p : ℝ} (hp : p ∈ Ioo (-1) 1) : StrictAntiOn (altitude p) (Icc 0 π) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (altitude_ct hp) ?_
  rw [interior_Icc]
  intro b hb
  obtain ⟨c,hc,hd⟩ := descent hp hb
  have hh : HasDerivAt (altitude p) c b := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hb.1] with t ht
    rw [altitude,ite_eq_right ht.ne']
  rw [hh.deriv]
  exact hc
end Lag
