module
public import L.Convolution

@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory Set

theorem half_line {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => f (c*t)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff f 0 hc).mpr (by rw [mul_zero]; exact h)

theorem poly_int (j : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => exp (-(c*t))*t^j) (Ioi (0:ℝ)) := by
  have h := (half_line (exp_int j) hc).integrable.div_const (c^j)
  simp only [mul_pow,←mul_assoc] at h
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp
  field_simp

theorem small_bes {z C t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) (hz : |z| ≤ C) :
    ‖bes (z*t)‖ ≤ exp (C/ε) * exp (ε*t) := by
  have hC := (abs_nonneg _).trans hz
  refine bes_bound (by positivity) (by positivity) ?_
  rw [abs_mul,abs_of_nonneg ht,←mul_assoc,div_mul_cancel₀ _ he.ne']
  gcongr

theorem monomial_int (j : ℕ) (z : ℝ) :
    IntegrableOn (fun t => exp (-t)*t^j/fac j * bes (z*t)) (Ioi 0) := by
  let ε : ℝ := 1/2
  have hp : 0 < ε := by norm_num [ε]
  have hf := fp j
  refine ((poly_int j hp).integrable.const_mul (exp (|z|/ε)/fac j)).mono'
    (show Continuous (fun t => exp (-t)*t^j/fac j * bes (z*t)) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (small_bes ht'.le hp (le_refl |z|)) (by positivity)).trans ?_
  rw [show -(ε*t) = -t+ε*t by unfold ε;ring,exp_add]
  exact le_of_eq (by ring)

@[fun_prop] theorem lag_ct (k : ℕ) : Continuous (laguerre k) := by
  unfold laguerre
  fun_prop

theorem lag_int (k m : ℕ) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => exp (-(c*t))*laguerre k (-(r*t))^m) (Ioi 0) := by
  have h := half_line (lag_expanded m k (r/c)).1 hc
  simp only [←mul_assoc,div_mul_cancel₀ _ hc.ne'] at h
  exact h
end Lag
