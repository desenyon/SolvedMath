module
public import L.CapArc
@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory Set Filter

theorem head_ct (n : ℕ) (s : ℝ) (z : ℂ) :
    Continuous (headTerm n s z) := by unfold headTerm level ray;fun_prop

theorem trace_head (n : ℕ) (s : ℝ) :
    traceArc (headInt n s) = Real.pi * cutTrace n s := by
  let g := fun t x => (ang t * headTerm n s (ang t) x).re
  have h (t) : (ang t * headInt n s (ang t)).re = ∫ x in startAngle s..Real.pi, g t x := by
    have hi := ((head_ct n s (ang t)).const_mul (ang t)).intervalIntegrable
      (μ:=volume) (startAngle s) Real.pi
    unfold headInt g
    rw [←intervalIntegral.integral_const_mul]
    exact (reCLM.intervalIntegral_comp_comm hi).symm
  have h' (x) : slice n 0 x s = (∫ t in (0:ℝ)..Real.pi, g t x)/Real.pi := by
    simp only [slice,traceArc,pow_zero,one_mul,g,headTerm]
  have hc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g headTerm level ray
    have ht := cont_ang
    fun_prop (disch:=first | exact fun x => ang_sinh_ne _ | exact fun x => mul_ne_zero two_ne_zero (ang_ne _))
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc (startAngle s) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ hh => ⟨Ioc_subset_Icc_self hh.1,Ioc_subset_Icc_self hh.2⟩)
  unfold traceArc cutTrace
  simp_rw [h,h',intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (start_le s)]
  rw [integral_integral_swap hi,mul_div_cancel₀ _ Real.pi_pos.ne',integral_div]

theorem head_real (n : ℕ) (s t : ℝ) : (headInt n s t).im = 0 := by
  have he (x : ℝ) : (headTerm n s t x).im = 0 := by
    have hp : headTerm n s t x =
        ↑(((Real.cosh t - Real.cos x)/Real.sinh t - s/(2*t))^n / Real.sinh t) := by
      unfold headTerm level ray
      push_cast
      rfl
    rw [hp,ofReal_im]
  have hi := (head_ct n s t).intervalIntegrable (μ:=volume) (startAngle s) Real.pi
  have hh : (∫ x in startAngle s..Real.pi, (headTerm n s t x).im) =
      (headInt n s t).im := imCLM.intervalIntegral_comp_comm hi
  rw [←hh]
  simp [he]

theorem const_head (n : ℕ) (s a b : ℝ) (h : ∀ x ∈ uIcc a b, x ≠ 0) :
    (headPrim n s b).im = (headPrim n s a).im := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => (headPrim n s x).im) (0:ℝ) t := by
    rw [←head_real n s t]
    exact pull_im (head_prim n s ⟨ofReal_ne_zero.mpr (h t ht),by simp [Real.pi_pos]⟩)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ => (0:ℝ)) hd
    (continuous_const.intervalIntegrable _ _)
  exact sub_eq_zero.mp (by simpa using e.symm)

theorem terrace_ang {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : ang t ∈ terrace := by
  refine ⟨ang_ne _,?_⟩
  rw [ang,exp_im]
  simp only [mul_I_re,mul_I_im,ofReal_im,ofReal_re,neg_zero,Real.exp_zero,one_mul]
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2,
    (Real.sin_le_one _).trans_lt (by linarith [Real.pi_gt_three])⟩

theorem head_jump (n : ℕ) (s : ℝ) {w : ℝ} (hw : 0 < w) :
    (headPrim n s (-↑w)).im - (headPrim n s w).im = Real.pi^2 * cutTrace n s := by
  have hr : ArcRegular (headInt n s) :=
    (head_diff n s).continuousOn.comp cont_ang.continuousOn
      (fun _ h => terrace_sub (terrace_ang h))
  have he := trace_primitive hr (G:=headPrim n s) (fun _ h => head_prim n s (terrace_ang h))
  rw [trace_head,eq_div_iff Real.pi_pos.ne'] at he
  have hl := const_head n s (-1) (-w) (fun _ h => (h.2.trans_lt
    (max_lt (by norm_num) (neg_neg_of_pos hw))).ne)
  have hu := const_head n s 1 w (fun _ h => (lt_of_lt_of_le
    (lt_min one_pos hw) h.1).ne')
  push_cast at hl hu
  rw [hl,hu,←he]
  ring
end Lag
