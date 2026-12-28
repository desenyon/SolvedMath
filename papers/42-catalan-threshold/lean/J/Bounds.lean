module
public import J.Base

@[expose] public section
noncomputable section
namespace Web
open Real Set intervalIntegral

theorem advance {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt u d x ∧ 0 ≤ d) : u a ≤ u b := by
  have hh (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt u (deriv u x) x ∧ 0 ≤ deriv u x := by
    obtain ⟨_,e,s⟩ := h _ hx
    rw [e.deriv]
    exact ⟨e,s⟩
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hh x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hh x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (hh x (interior_subset hx)).2) (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab

theorem tan_est {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π/4) : tan y ≤ y + 2*y^3/3 := by
  have h := advance (u := fun x => x + 2*x^3/3 - tan x) hy (by
    intro x hx
    have hl := hx.2.trans hu
    have ha := cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos] : π/4 ≤ π) hl
    rw [cos_pi_div_four] at ha
    have hp : 0 < cos x := lt_of_lt_of_le (by positivity) ha
    have hb : 1/2 ≤ cos x ^ 2 := by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
    have hs : sin x ^ 2 ≤ x^2 :=
      pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos])) (sin_le hx.1) _
    have id' := hasDerivAt_id' x
    refine ⟨_, (id'.add (((id'.pow 3).const_mul 2).div_const 3)).sub
      (hasDerivAt_tan hp.ne'), ?_⟩
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    norm_num
    nlinarith [sin_sq_add_cos_sq x,mul_le_mul_of_nonneg_right hb (sq_nonneg x)])
  rw [tan_zero] at h
  linarith

theorem f_low {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    log 2 - π^2*x^2 - π^4*x^4/3 ≤ f x := by
  have h := advance (u := fun t => f t + π^2*t^2 + π^4*t^4/3) hx (by
    intro t ht
    have hq := ht.2.trans hu
    have hz : t ∈ zone := ⟨by linarith [ht.1],by linarith⟩
    have ha := tan_est (mul_nonneg pi_pos.le ht.1) (by nlinarith [pi_pos] : π*t ≤ π/4)
    have it := hasDerivAt_id' t
    refine ⟨_, ((df hz).add ((it.pow 2).const_mul (π^2))).add
      (((it.pow 4).const_mul (π^4)).div_const 3), ?_⟩
    norm_num [slope]
    linarith [mul_le_mul_of_nonneg_left ha pi_pos.le])
  have h0 : f 0 = log 2 := by simp [f]
  rw [h0] at h
  linarith

theorem c_bound : 0.92 < c := by
  have h := advance (u := fun x => H x - x*log 2 + π^2*x^3/3 + π^4*x^5/15)
    (by norm_num : (0:ℝ) ≤ 1/4) (by
      intro x hx
      have hz : x ∈ zone := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have i := hasDerivAt_id' x
      refine ⟨_, (((dH hz).sub (i.mul_const (log 2))).add
        (((i.pow 3).const_mul (π^2)).div_const 3)).add
        (((i.pow 5).const_mul (π^4)).div_const 15),?_⟩
      norm_num
      linarith [f_low hx.1 hx.2])
  rw [show H 0 = 0 by simp [H]] at h
  unfold c
  linarith [log_two_gt_d9,pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2,
    pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4]

abbrev edge : ℝ := 0.2501

theorem edge_mem : edge ∈ zone := by norm_num [zone,edge]

theorem edge_est : -6.3 ≤ slope edge := by
  have h := advance (u := fun t => 4*t - tan t) (by unfold edge; linarith [pi_pos] : π/4 ≤ π*edge) (by
    intro t ht
    have h0 : 0 ≤ t := by linarith [ht.1,pi_pos]
    have h1 : t ≤ 1 := by unfold edge at ht; linarith [ht.2,pi_lt_d4]
    have hc : 1/2 ≤ cos t := by nlinarith [one_sub_sq_div_two_le_cos (x := t)]
    refine ⟨_, ((hasDerivAt_id' t).const_mul 4).sub (hasDerivAt_tan (by linarith)),?_⟩
    rw [sub_nonneg,div_le_iff₀ (by nlinarith : 0 < cos t ^ 2)]
    nlinarith)
  rw [tan_pi_div_four] at h
  have he : tan (π*edge) ≤ 1.0013 := by unfold edge at *; linarith [pi_lt_d4]
  unfold slope
  nlinarith [pi_lt_d4,mul_le_mul_of_nonneg_left he pi_pos.le]

theorem window {x : ℝ} (hx : -edge ≤ x) (hy : x ≤ edge) : x ∈ zone :=
  ⟨by unfold edge at hx; linarith,by unfold edge at hy; linarith⟩

theorem slope_band {x : ℝ} (hx : -edge ≤ x) (hy : x ≤ edge) :
    -6.3 ≤ slope x ∧ slope x ≤ 6.3 := by
  have h := window hx hy
  have e : slope (-edge) = -slope edge := by simp [slope]
  constructor
  · exact edge_est.trans (decreasing.antitoneOn h edge_mem hy)
  · have hc := decreasing.antitoneOn (window le_rfl (by norm_num [edge])) h hx
    rw [e] at hc
    exact hc.trans (neg_le.mpr edge_est)

theorem floor_edge : H (1/4) - 3.15/10^8 ≤ H edge := by
  have lin (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) edge) : -6.3*(x-1/4) ≤ f x := by
    have h := advance (u := fun t => f t + 6.3*t) hx.1 (by
      intro t ht
      have hl : -edge ≤ t := by unfold edge; linarith [ht.1]
      have hu := ht.2.trans hx.2
      exact ⟨_, (df (window hl hu)).add ((hasDerivAt_id' t).const_mul 6.3),
        by linarith [(slope_band hl hu).1]⟩)
    rw [f_quarter] at h
    linarith
  have h := advance (u := fun x => H x + 3.15*(x-1/4)^2)
    (by norm_num [edge] : (1/4:ℝ) ≤ edge) (by
      intro x hx
      refine ⟨_, (dH (window (by unfold edge; linarith [hx.1]) hx.2)).add
        ((((hasDerivAt_id' x).sub_const (1/4)).pow 2).const_mul 3.15), ?_⟩
      norm_num
      linarith [lin x hx])
  unfold edge at *
  linarith
