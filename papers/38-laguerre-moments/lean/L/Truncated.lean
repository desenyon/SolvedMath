module
public import L.Tail

@[expose] public section
noncomputable section
namespace Lag
open Complex Set Finset

theorem spectral_real (n : ℕ) (x : ℝ) :
    spectral n x =
      ↑((∑ i ∈ range (n+1), bin n i ^ 2 * Real.exp (2*x)^i) /
        (Real.exp (2*x)-1)^n / Real.sinh x) := by
  rw [spectral_exp,chart_real]
  push_cast
  rfl

theorem partial_real (n : ℕ) (q x : ℝ) :
    partialExp n q x = ↑(∑ i ∈ range (n+1), (q*x)^i/fac i) := by
  unfold partialExp fac
  push_cast
  rfl

theorem spec_ct (n : ℕ) : ArcRegular (spectral n) := by
  have h : ContinuousOn (fun x => regularSpec n (ang x) / (ang x)^(n+1)) (Icc 0 Real.pi) :=
    (disc_regular (regularSpec_diff n)).div (cont_ang.continuousOn.pow _)
      (fun x _ => pow_ne_zero _ (ang_ne x))
  refine h.congr fun x _ => ?_
  simp [regularSpec_eq n (ang_disc x) (ang_ne x),mul_div_cancel_left₀ _ (pow_ne_zero _ (ang_ne x))]

theorem trace_sub {f g : ℂ → ℂ} (hf : ArcRegular f) (hg : ArcRegular g) :
    traceArc (fun z => f z - g z) = traceArc f - traceArc g := by
  simp only [traceArc,mul_sub,sub_re,←sub_div]
  rw [intervalIntegral.integral_sub]
  · exact (continuous_re.comp_continuousOn (cont_ang.continuousOn.mul hf)).intervalIntegrable_of_Icc Real.pi_pos.le
  · exact (continuous_re.comp_continuousOn (cont_ang.continuousOn.mul hg)).intervalIntegrable_of_Icc Real.pi_pos.le

theorem trace_expansion (q : ℝ) (n : ℕ) :
    traceArc (fun z => exp (q*z) * spectral n z) =
      traceArc (fun z => partialExp n q z * spectral n z) := by
  let f := fun z => restExt n q z * regularSpec n z
  have e {z} (hz : z ∈ disc) (h : z ≠ 0) :
      f z = exp (q*z) * spectral n z - partialExp n q z * spectral n z := by
    unfold f
    rw [rest_eq _ _ h,regularSpec_eq n hz h,←sub_mul]
    field_simp
  have hr (x : ℝ) (hx : x ≠ 0) (h : x ∈ Set.Icc (-1) 1) : (f x).im = 0 := by
    rw [e (disc_real h) (ofReal_ne_zero.mpr hx),spectral_real,partial_real,
      ←ofReal_mul,←ofReal_exp,←ofReal_mul,←ofReal_mul,←ofReal_sub,ofReal_im]
  have ht := trace_null ((rest_diff n q).mul (regularSpec_diff n)) hr
  have hc : Continuous (fun x => exp (q*ang x)) := by fun_prop
  have hc' : Continuous (fun x => partialExp n q (ang x)) := by unfold partialExp;fun_prop
  apply sub_eq_zero.mp
  rw [←trace_sub (f:=fun z => exp (q*z) * spectral n z) (g:=fun z => partialExp n q z * spectral n z) (hc.continuousOn.mul (spec_ct n)) (hc'.continuousOn.mul (spec_ct n))]
  exact (trace_congr (f:=fun z => exp (q*z) * spectral n z - partialExp n q z * spectral n z) (g:=f) (fun x _ => (e (ang_disc x) (ang_ne x)).symm)).trans ht

def coeffTrace (n i : ℕ) := traceArc (fun z => z^i * spectral n z)

theorem trace_series (q : ℝ) (n : ℕ) :
    traceArc (fun z => exp (q*z) * spectral n z) =
      ∑ i ∈ range (n+1), q^i/fac i * coeffTrace n i := by
  let f := fun i z => (↑(q^i/fac i):ℂ) * (z^i * spectral n z)
  have e (z) : partialExp n q z * spectral n z = ∑ i ∈ range (n+1), f i z := by
    rw [partialExp,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold f fac
    rw [mul_pow]
    push_cast
    ring
  rw [trace_expansion]
  simp_rw [e]
  rw [trace_sum _ f (fun i _ => continuousOn_const.mul
      ((cont_ang.continuousOn.pow i).mul (spec_ct n)))]
  simp only [f,trace_mul,coeffTrace]
end Lag
