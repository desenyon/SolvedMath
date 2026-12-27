module
public import M.Shape

@[expose] public section
noncomputable section
namespace Modulus
open Real Set
variable {x y r : ℝ}

theorem rate_times (hx : 0 < x) : (1+rate x)*(1-tilt x) = 1 := by
  rw [rate,add_mul,div_mul_cancel₀ _ (sub_pos.mpr (tilt_lt hx)).ne']
  ring

theorem rate_strict : StrictMonoOn rate (Ioi 0) := by
  intro x hx y hy h
  rw [rate,rate,div_lt_div_iff₀ (sub_pos.mpr (tilt_lt hx)) (sub_pos.mpr (tilt_lt hy))]
  linarith [tilt_mono hx hy h]

theorem has_scale (hr : 0 < r) : ∃ x, 0 < x ∧ rate x = r := by
  let a := r/(1+r)
  let b := 2+2*r
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hb : 1 < b := by unfold b; linarith
  have hlo : tilt a ≤ a := (tilt_small ha).le.trans
    (div_le_self ha.le (by linarith))
  have hhi : a ≤ tilt b := by
    apply le_trans _ (tilt_large (by linarith : 0 < b))
    have h : 1/(1+b)^2 ≤ 1/(1+b) :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have he : a ≤ 1-2/(1+b) := by
      unfold a b
      field_simp
      linarith
    linarith [show 2/(1+b) = 2*(1/(1+b)) by ring]
  have hc : ContinuousOn tilt (Icc a b) :=
    fun _ h => (tilt_deriv (ha.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (ha'.trans hb).le hc
    (show a ∈ Icc (tilt a) (tilt b) from ⟨hlo,hhi⟩)
  refine ⟨z,ha.trans_le hz.1,?_⟩
  rw [rate,e,div_eq_iff (sub_pos.mpr ha').ne']
  unfold a; field_simp; ring

def scale (r : ℝ) := if h : 0 < r then (has_scale h).choose else 0
def lower (r : ℝ) := ordinate (scale r)

theorem scale_pos (hr : 0 < r) : 0 < scale r := by
  rw [scale,dite_eq_left hr]; exact (has_scale hr).choose_spec.1

theorem rate_scale (hr : 0 < r) : rate (scale r) = r := by
  rw [scale,dite_eq_left hr]; exact (has_scale hr).choose_spec.2

theorem scale_rate (hx : 0 < x) : scale (rate x) = x :=
  rate_strict.injOn (scale_pos (rate_pos hx)) hx (rate_scale (rate_pos hx))

def logSpeed (x : ℝ) := tiltD x / (tilt x * (1-tilt x))

theorem logSpeed_pos (hx : 0 < x) : 0 < logSpeed x :=
  div_pos (tiltD_pos hx) (mul_pos (tilt_pos hx) (sub_pos.mpr (tilt_lt hx)))

theorem logRate_deriv (hx : 0 < x) :
    HasDerivAt (fun z => log (rate z)) (logSpeed x) x := by
  have h := tilt_deriv hx
  have ht := sub_pos.mpr (tilt_lt hx)
  have hz := tilt_pos hx
  convert (h.div (h.const_sub 1) ht.ne').log (rate_pos hx).ne' using 1
  · funext z; rfl
  simp only [Pi.div_apply]
  unfold logSpeed
  field_simp; ring

theorem ordinate_deriv (hx : 0 < x) :
    HasDerivAt ordinate (slope x * logSpeed x) x := by
  have h := tilt_pos hx
  have ht := sub_pos.mpr (tilt_lt hx)
  unfold ordinate
  convert ((phi_deriv hx).sub (((tilt_deriv hx).const_sub 1).mul
    (cost_deriv hx))).const_mul 2 using 1
  unfold slope logSpeed
  field_simp; ring

theorem tangent (hx : 0 < x) (hr : 0 < r) :
    ordinate x + slope x * (log r - log (rate x)) ≤ lower r := by
  let f := fun t => ordinate t - slope x * log (rate t)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((slope t - slope x) * logSpeed t) t := by
    unfold f
    convert (ordinate_deriv ht).sub ((logRate_deriv ht).const_mul (slope x)) using 1
    ring
  have hh := valley hd hx (scale_pos hr)
    (fun t ht h => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (slope_mono ht hx h)) (logSpeed_pos ht).le)
    (fun t h => mul_nonneg (sub_nonneg.mpr (slope_mono hx (hx.trans_le h) h))
      (logSpeed_pos (hx.trans_le h)).le)
  unfold f at hh
  rw [rate_scale hr] at hh
  unfold lower
  linarith

theorem optimum (hy : 0 < y) (hr : 0 < r) :
    2*(phi y - cost y/(1+r)) ≤ lower r := by
  let x := scale r
  have hx := scale_pos hr
  let f := fun t => (1-tilt x)*cost t-phi t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((tilt t-tilt x)*(t/(1+t))) t := by
    unfold f
    convert ((cost_deriv ht).const_mul (1-tilt x)).sub (phi_deriv ht) using 1
    ring
  have hh := valley hd hx hy
    (fun t ht h => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (tilt_mono.monotoneOn ht hx h)) (by positivity))
    (fun t h => mul_nonneg (sub_nonneg.mpr (tilt_mono.monotoneOn hx (hx.trans_le h) h))
      (by have := hx.trans_le h; positivity))
  have he : cost y/(1+r) = (1-tilt x)*cost y := by
    rw [div_eq_iff (by positivity : 1+r ≠ 0)]
    have e := rate_times hx
    rw [rate_scale hr] at e
    unfold x
    linear_combination -cost y * e
  rw [he]
  change _ ≤ ordinate x
  unfold f at hh
  unfold ordinate
  linarith

end Modulus
