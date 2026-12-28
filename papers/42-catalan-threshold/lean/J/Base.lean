module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Web
open Real Set intervalIntegral

def f (x : ℝ) := log 2 + 2 * log (cos (π*x))
def slope (x : ℝ) := -2*π*tan (π*x)
def H (x : ℝ) := ∫ u in (0:ℝ)..x, f u
def c := 8 * H (1/4)
def G := 2 * ∫ t in (0:ℝ)..π/4, log (2*cos t)

theorem c_eq : c = 8*G/π - log 4 := by
  have hc (x : ℝ) (hx : x ∈ Icc 0 (π/4)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos], by linarith [hx.2,pi_pos]⟩
  have cint : IntervalIntegrable (fun x => log (cos x)) MeasureTheory.volume 0 (π/4) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by positivity : 0 ≤ π/4)]
      exact continuous_cos.continuousOn.log (fun x hx => (hc x hx).ne'))
  have he : G = 2 * ∫ t in (0:ℝ)..π/4, (log 2 + log (cos t)) := by
    unfold G
    congr 1
    apply integral_congr
    rw [uIcc_of_le (by positivity : 0 ≤ π/4)]
    exact fun x hx => log_mul (by norm_num) (hc x hx).ne'
  have hc2 : IntervalIntegrable (fun x => 2 * log (cos (π*x))) MeasureTheory.volume 0 (1/4) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
      exact continuousOn_const.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.log
        (fun x hx => (hc _ ⟨mul_nonneg pi_pos.le hx.1,by nlinarith [hx.2,pi_pos]⟩).ne')))
  rw [c,H,he,integral_add intervalIntegrable_const cint,integral_const]
  unfold f
  rw [integral_add intervalIntegrable_const hc2,integral_const,integral_const_mul,
    integral_comp_mul_left (fun t => log (cos t)) pi_ne_zero, mul_zero, mul_one_div,
    show (4:ℝ)=2^2 by norm_num, log_pow]
  simp only [smul_eq_mul,sub_zero,Nat.cast_ofNat]
  norm_num
  field_simp
  ring

abbrev zone := Ioo (-(1/2:ℝ)) (1/2)

theorem inside {x : ℝ} (hx : x ∈ zone) : π*x ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by nlinarith [pi_pos,hx.1],by nlinarith [pi_pos,hx.2]⟩

theorem df {x : ℝ} (hx : x ∈ zone) : HasDerivAt f (slope x) x := by
  have h := ((((hasDerivAt_id' x).const_mul π).cos).log
    (cos_pos_of_mem_Ioo (inside hx)).ne').const_mul 2
  convert h.const_add (log 2) using 1
  · rfl
  unfold slope
  rw [tan_eq_sin_div_cos]
  ring

theorem decreasing : StrictAntiOn slope zone := by
  intro x hx y hy h
  exact mul_lt_mul_of_neg_left (strictMonoOn_tan (inside hx) (inside hy)
    (mul_lt_mul_of_pos_left h pi_pos)) (by nlinarith [pi_pos])

theorem ci {a b : ℝ} (ha : a ∈ zone) (hb : b ∈ zone) :
    ContinuousOn f (uIcc a b) := fun _ hx =>
  (df (ordConnected_Ioo.uIcc_subset ha hb hx)).continuousAt.continuousWithinAt

theorem fi {a b : ℝ} (ha : a ∈ zone) (hb : b ∈ zone) :
    IntervalIntegrable f MeasureTheory.volume a b := (ci ha hb).intervalIntegrable

theorem zero_mem : (0:ℝ) ∈ zone := by norm_num [zone]
theorem quarter_mem : (1/4:ℝ) ∈ zone := by norm_num [zone]

theorem dH {x : ℝ} (hx : x ∈ zone) : HasDerivAt H (f x) x := by
  apply integral_hasDerivAt_right (fi zero_mem hx) _ (df hx).continuousAt
  apply MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter
  apply Measurable.stronglyMeasurable
  unfold f
  fun_prop

theorem f_neg (x : ℝ) : f (-x) = f x := by simp [f]
theorem f_quarter : f (1/4) = 0 := by
  unfold f
  rw [mul_one_div,cos_pi_div_four,log_div (by positivity) (by norm_num),log_sqrt (by norm_num)]
  ring
