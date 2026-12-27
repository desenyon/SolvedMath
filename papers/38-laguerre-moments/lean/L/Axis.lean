module
public import L.Latitude

@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

theorem gap_axis {a : ℝ} (h : a ≠ 0) : 0 < gap a 0 := by
  simpa [gap] using one_lt_cosh.mpr h

theorem absc_axis_bd {a : ℝ} (ha : 0 ≤ a) : absc a 0 ∈ Icc 0 a := by
  rcases ha.eq_or_lt with rfl|h
  · simp
  have hg := gap_axis h.ne'
  have hs : a < sinh a := lt_of_not_ge (mt sinh_le_self_iff.mp h.not_ge)
  rw [absc,sinc_zero,mul_one]
  refine ⟨div_nonneg (sub_nonneg.mpr hs.le) hg.le,(div_le_iff₀ hg).mpr ?_⟩
  rw [gap,cos_zero]
  linarith [hyper_pos h]

theorem absc_axis_limit : ContinuousAt (fun a => absc a 0) 0 := by
  have h (x : ℝ) : |absc x 0| ≤ |x| := by
    rcases le_total 0 x with hx|hx
    · have e := absc_axis_bd hx
      rw [abs_of_nonneg e.1,abs_of_nonneg hx];exact e.2
    · have e := absc_axis_bd (neg_nonneg.mpr hx)
      rw [absc_neg] at e
      rw [abs_of_nonpos (by linarith [e.1] : absc x 0 ≤ 0),abs_of_nonpos hx]
      exact e.2
  rw [ContinuousAt,absc_zero]
  exact squeeze_zero_norm (fun x => by simpa using h x)
    (by simpa using (continuous_abs.tendsto (0:ℝ)))

theorem absc_ct_a {b : ℝ} (h : b ∈ Icc 0 π) : Continuous (fun a => absc a b) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rcases h.1.eq_or_lt with hb|hb
  · subst b
    by_cases ha : a = 0
    · subst a;exact absc_axis_limit
    exact (absc_deriv (gap_axis ha).ne').continuousAt
  exact (absc_deriv (strip_gap_pos a ⟨hb,h.2⟩).ne').continuousAt

theorem rateA_axis {a : ℝ} (ha : 0 < a) : 0 < rateA a 0 := by
  rw [rateA_formula,sinc_zero,cos_zero,sub_self,mul_zero,zero_mul,zero_add,zero_add,one_mul]
  exact div_pos (sub_pos.mpr (hyper_strict ha)) (pow_pos (gap_axis ha.ne') 2)

theorem axis_increasing : StrictMono (fun a => absc a 0) := by
  have hm : StrictMonoOn (fun a => absc a 0) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (absc_ct_a ⟨le_rfl,pi_pos.le⟩).continuousOn ?_
    rw [interior_Ici]
    intro x hx
    have hp : 0 < x := hx
    rw [(absc_deriv (gap_axis hp.ne').ne').deriv]
    exact rateA_axis hp
  intro x y hxy
  rcases le_total 0 x with hx|hx
  · exact hm hx (hx.trans hxy.le) hxy
  rcases le_total y 0 with hy|hy
  · simpa using hm (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)
  by_cases h : x = 0
  · subst x; exact hm le_rfl hy hxy
  have h0 := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (neg_nonneg.mpr hx)
    (neg_pos.mpr (lt_of_le_of_ne hx h))
  dsimp only at h0
  rw [absc_zero,absc_neg] at h0
  exact lt_of_lt_of_le (neg_pos.mp h0) (absc_axis_bd hy).1

theorem absc_mono {b : ℝ} (h : b ∈ Icc 0 π) : StrictMono (fun a => absc a b) := by
  rcases h.1.eq_or_lt with he|he
  · rw [←he];exact axis_increasing
  exact absc_strict ⟨he,h.2⟩

theorem absc_ct_b (a b : ℝ) : ContinuousAt (absc a) b := by
  by_cases ha : a = 0
  · simp [ha,show absc 0 = fun _ => 0 from funext absc_zero];exact continuousAt_const
  have hn : 0 < gap a b := sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr ha))
  unfold absc gap
  have hc := continuous_sinc.continuousAt (x:=b)
  fun_prop (disch:=exact hn.ne')

end Lag
