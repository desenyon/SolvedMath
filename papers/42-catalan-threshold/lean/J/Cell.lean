module
public import J.Envelope
public import J.Bounds

@[expose] public section
noncomputable section
namespace Web
open Real Set intervalIntegral

theorem H_neg (x : ℝ) : H (-x) = -H x := by
  have h := integral_comp_neg (a := 0) (b := x) f
  simp only [f_neg,neg_zero] at h
  rw [H,H,integral_symm,h]

theorem secant {x y : ℝ} (hx : x ∈ zone) (hy : y ∈ zone) (h : x < y) :
    ∃ t ∈ Ioo x y, f y - f x = slope t*(y-x) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f slope h
    (fun i hi => (df (between hx hy hi)).continuousAt.continuousWithinAt)
    (fun _ hi => df (between hx hy (Ioo_subset_Icc_self hi)))
  exact ⟨t,ht,((eq_div_iff (by linarith : y-x ≠ 0)).mp he).symm⟩

theorem trap {a b : ℝ} (ha : a ∈ zone) (hb : b ∈ zone) (h : a < b) :
    (b-a)*(f a+f b)/2 < H b-H a := by
  let u := fun x => H x - (x-a)*(f a + f x)/2
  have hu (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt u (f x - (1*(f a+f x)+(x-a)*slope x)/2) x := by
    have hz := between ha hb hx
    exact (dH hz).sub ((((hasDerivAt_id' x).sub_const a).mul
      ((df hz).const_add (f a))).div_const 2)
  have hm : StrictMonoOn u (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hu x hx').deriv]
    rw [interior_Icc] at hx
    have hz := between ha hb hx'
    obtain ⟨t,ht,he⟩ := secant ha hz hx.1
    have hs := decreasing (between ha hz (Ioo_subset_Icc_self ht)) hz ht.2
    nlinarith [mul_lt_mul_of_pos_right hs (sub_pos.mpr hx.1)]
  have e := hm (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  unfold u at e
  linarith

theorem min_end {x b : ℝ} (hb : b < 1/2) (hx : -b ≤ x) (hu : x ≤ b) : f b ≤ f x := by
  have h : 0 ≤ |x| := abs_nonneg _
  have he := abs_le.mpr ⟨hx,hu⟩
  have eq : f |x| = f x := by rcases le_total 0 x with ha|ha
                              · rw [abs_of_nonneg ha]
                              · rw [abs_of_nonpos ha,f_neg]
  rw [← eq]
  rcases he.eq_or_lt with hh|hh
  · rw [hh]
  have ha : |x| ∈ zone := ⟨by linarith,by linarith⟩
  have hc : b ∈ zone := ⟨by linarith,hb⟩
  obtain ⟨t,ht,et⟩ := secant ha hc hh
  have hz := decreasing zero_mem (between ha hc (Ioo_subset_Icc_self ht)) (h.trans_lt ht.1)
  rw [show slope 0 = 0 by simp [slope]] at hz
  nlinarith [mul_neg_of_neg_of_pos hz (sub_pos.mpr hh)]

theorem trap_lower {a b : ℝ} (ha : -edge ≤ a) (hb : b ≤ edge) (h : a < b) :
    H b-H a ≤ (b-a)*((f a+f b)/2 + 7*(b-a)) := by
  have h1 := window ha (h.le.trans hb)
  have h2 := window (ha.trans h.le) hb
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope H f h
    (fun i hi => (dH (between h1 h2 hi)).continuousAt.continuousWithinAt)
    (fun _ hi => dH (between h1 h2 (Ioo_subset_Icc_self hi)))
  have hz := between h1 h2 (Ioo_subset_Icc_self ht)
  obtain ⟨x,hx,ex⟩ := secant h1 hz ht.1
  obtain ⟨y,hy,ey⟩ := secant hz h2 ht.2
  have hq := (slope_band (ha.trans hx.1.le) ((hx.2.le.trans ht.2.le).trans hb)).2
  have hr := (slope_band ((ha.trans ht.1.le).trans hy.1.le) (hy.2.le.trans hb)).1
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he, mul_comm (f t)]
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr h).le
  linarith [mul_le_mul_of_nonneg_right hq (sub_pos.mpr ht.1).le,
    mul_le_mul_of_nonneg_right hr (sub_pos.mpr ht.2).le]
