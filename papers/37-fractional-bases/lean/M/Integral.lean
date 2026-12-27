module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import M.Taylor

@[expose] public section
noncomputable section
namespace Modulus
open Real Set Filter MeasureTheory Topology

def kernel (x : ℝ) := exp (-x)/x
def tail (b : ℝ) := ∫ x in Ioi b, kernel x

theorem kernel_meas : Measurable kernel := by unfold kernel; fun_prop

theorem kernel_cont {b : ℝ} (hb : 0 < b) : ContinuousAt kernel b := by
  unfold kernel; have := hb.ne'; fun_prop

theorem kernel_int {b : ℝ} (hb : 0 < b) : IntegrableOn kernel (Ioi b) := by
  have he : IntegrableOn (fun x => exp (-x)/b) (Ioi b) :=
    (integrableOn_exp_neg_Ioi b).div_const b
  apply he.mono' kernel_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have h : b < x := hx
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < kernel x from div_pos (exp_pos _) (hb.trans h))]
  exact div_le_div_of_nonneg_left (exp_pos _).le hb h.le

theorem tail_deriv {b : ℝ} (hb : 0 < b) : HasDerivAt tail (-(exp (-b)/b)) b := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (IntervalIntegrable.refl (f := kernel) (μ := volume) (a := b))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ hx => kernel_cont hx) b hb)
    (kernel_cont hb)
  apply (h.add_const (tail b)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with t ht
  exact (intervalIntegral.integral_interval_add_Ioi (kernel_int ht) (kernel_int hb)).symm

theorem tail_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ tail b := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x h
  exact div_nonneg (exp_pos _).le (hb.trans h).le

theorem tail_upper {b : ℝ} (hb : 0 < b) : tail b ≤ exp (-b)/b := by
  rw [←integral_exp_neg_Ioi b,←integral_div]
  apply setIntegral_mono_on (kernel_int hb) ((integrableOn_exp_neg_Ioi b).div_const b)
    measurableSet_Ioi
  exact fun x hx => div_le_div_of_nonneg_left (exp_pos _).le hb (le_of_lt hx)

theorem tail_correction {b : ℝ} (hb : 0 < b) (hu : b ≤ 8) :
    -log b - 5773/10000 + partialEin 35 b ≤ tail b := by
  let f := fun x => -log x - 5773/10000 + partialEin 35 x - tail x
  have der (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((exp (-x) - partialExp 35 x)/x) x := by
    unfold f
    convert ((((hasDerivAt_log hx.ne').neg.sub_const (5773/10000)).add
      (partialEin_deriv 35 hx)).sub (tail_deriv hx)) using 1
    field_simp; ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (exp (-x)-partialExp 35 x)/x)
      (convex_Ioi 0) (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hp : 0 < x := interior_subset hx
    have he := partialExp_bound 35 hp.le
    norm_num at he
    exact div_nonneg (by linarith) hp.le
  have h8 : f 8 ≤ 0 := by
    have hl := (Cert.log_box (x:=8) (l:=20794415/10000000) (h:=20794416/10000000)
      (by decide +kernel)).1
    norm_num at hl
    have h : partialEin 35 8 ≤ 265674/100000 := by
      norm_num [partialEin,Finset.sum_range_succ,Nat.factorial]
    unfold f
    linarith [tail_nonneg (b:=8) (by norm_num)]
  exact sub_nonpos.mp ((hm hb (show 0 < (8:ℝ) by norm_num) hu).trans h8)

end Modulus
