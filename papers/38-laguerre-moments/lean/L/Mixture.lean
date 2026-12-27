module
public import L.Mode
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace Lag
open Real Set MeasureTheory Finset

theorem bound_mode (k m : ℕ) {a d t y ε C : ℝ}
    (hd : d^2=1) (ha : m + 2*ε ≤ a) (ht : 0 ≤ t) (he : 0 < ε)
    (hy : |freq d k * y| ≤ C) :
    ‖mode m d a y k t‖ ≤
      exp (C/ε) * ‖exp (-(ε*t))*laguerre k (-(2*d*t))^m‖ := by
  unfold mode wave
  rw [mul_pow,←exp_nat_mul,←mul_assoc,←exp_add,norm_mul,norm_mul,
    Real.norm_eq_abs,abs_of_pos (exp_pos _), norm_mul (exp (-(ε*t))),
    Real.norm_eq_abs (exp (-(ε*t))),abs_of_pos (exp_pos _)]
  have h := small_bes ht he hy
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [show ∀ u v w z : ℝ, u*v*(w*z) = w*((u*z)*v) by intros;ring,←exp_add]
  have hd' : d ≤ 1 := by nlinarith [sq_nonneg (d-1)]
  have h' : -(a*t) + m*(d*t) + ε*t ≤ -(ε*t) := by
    have h₁ : m*d ≤ (m:ℝ) := by simpa using mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg m)
    linarith [mul_le_mul_of_nonneg_right h₁ ht,mul_le_mul_of_nonneg_right ha ht]
  gcongr

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem admissible_integral (g : α → ℕ → ℝ)
    (hi : ∀ k, Integrable (fun p => g p k) μ)
    (h : ∀ p, Admissible (g p)) : Admissible (fun k => ∫ p, g p k ∂μ) := by
  intro s a ha
  simp only [←integral_const_mul]
  rw [←integral_finsetSum _ (fun k _ => (hi k).const_mul (a k))]
  exact integral_nonneg fun p => h p s a ha

theorem mode_int [TopologicalSpace α] [OpensMeasurableSpace α]
    [IsFiniteMeasure μ] (m k : ℕ) {d a Y : ℝ} (hd : d^2=1) (ha : m < a)
    {b y : α → ℝ} (hb : Continuous b) (hy : Continuous y)
    (hba : ∀ p, a ≤ b p) (hyY : ∀ p, |y p| ≤ Y) :
    Integrable (fun z : α × ℝ => mode m d (b z.1) (y z.1) k z.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  let ε := (a-m)/2
  have he : 0 < ε := by unfold ε;linarith
  let C := |freq d k| * Y
  have h := ((lag_int k m (2*d) he).integrable.norm.const_mul (exp (C/ε))).comp_snd μ
  apply h.mono'
  · apply Continuous.aestronglyMeasurable
    unfold mode wave
    fun_prop
  have ht : ∀ᵐ z ∂μ.prod (volume.restrict (Ioi (0:ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ht] with z hz
  refine bound_mode k m hd (by unfold ε;linarith [hba z.1]) hz.le he ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hyY _) (abs_nonneg _)
end Lag
