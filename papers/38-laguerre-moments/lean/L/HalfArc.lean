module
public import L.Angle
public import L.Jump
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory Set Filter

def traceArc (f : ℂ → ℂ) : ℝ :=
  (∫ x in (0:ℝ)..Real.pi, (ang x * f (ang x)).re) / Real.pi

def ArcRegular (f : ℂ → ℂ) := ContinuousOn (fun x => f (ang x)) (Icc 0 Real.pi)

theorem trace_congr {f g : ℂ → ℂ} (h : ∀ x ∈ Icc 0 Real.pi, f (ang x) = g (ang x)) :
    traceArc f = traceArc g := by
  unfold traceArc
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le Real.pi_pos.le]
  intro x hx
  dsimp only
  rw [h x hx]

theorem trace_sum {α : Type} (s : Finset α) (f : α → ℂ → ℂ) (h : ∀ i ∈ s, ArcRegular (f i)) :
    traceArc (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, traceArc (f i) := by
  simp only [traceArc,Finset.mul_sum,re_sum,←Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum]
  intro i hi
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le Real.pi_pos.le]
  exact continuous_re.comp_continuousOn (cont_ang.continuousOn.mul (h i hi))

theorem trace_mul (c : ℝ) (f : ℂ → ℂ) :
    traceArc (fun z => c*f z) = c * traceArc f := by
  have e (x : ℝ) : (ang x * (↑c * f (ang x))).re = c * (ang x * f (ang x)).re := by
    rw [mul_left_comm];simp
  simp only [traceArc,e,intervalIntegral.integral_const_mul,mul_div_assoc]

@[simp] theorem ang_zero : ang 0 = 1 := by simp [ang]
@[simp] theorem ang_pi : ang Real.pi = -1 := by simp [ang,exp_pi_mul_I]

theorem ang_deriv (x : ℝ) : HasDerivAt ang (ang x * I) x := by
  simpa [one_mul,ang] using! ((ofRealCLM.hasDerivAt (x:=x)).mul_const I).cexp

theorem trace_primitive {f G : ℂ → ℂ} (hc : ArcRegular f)
    (h : ∀ x ∈ Icc 0 Real.pi, HasDerivAt G (f (ang x)) (ang x)) :
    traceArc f = ((G (-1)).im - (G 1).im) / Real.pi := by
  have hd (x) (hx : x ∈ Icc 0 Real.pi) :
      HasDerivAt (fun t => (G (ang t)).im) (ang x * f (ang x)).re x := by
    have H := imCLM.hasFDerivAt.comp_hasDerivAt x ((h x hx).scomp x (ang_deriv x))
    rw [smul_eq_mul] at H
    change HasDerivAt (fun t => (G (ang t)).im) (ang x * I * f (ang x)).im x at H
    rwa [mul_right_comm,mul_I_im] at H
  have hi : ContinuousOn (fun x => (ang x * f (ang x)).re) (Icc 0 Real.pi) :=
    continuous_re.comp_continuousOn (cont_ang.continuousOn.mul hc)
  unfold traceArc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => (G (ang t)).im) (by rw [uIcc_of_le Real.pi_pos.le]; exact hd)
    (hi.intervalIntegrable_of_Icc Real.pi_pos.le),ang_pi,ang_zero]

def chart (z : ℂ) := exp (2*z)-1

theorem chart_deriv (z : ℂ) : HasDerivAt chart (2 * exp (2*z)) z := by
  rw [mul_comm 2 (exp _)]
  simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul 2).cexp).sub_const 1)

theorem chart_upper {x : ℝ} (hx : x ∈ Icc 0 Real.pi) : Upper (chart (ang x)) := by
  rcases hx.1.eq_or_lt with h|h
  · right
    rw [←h,ang_zero,chart,mul_one,show (2:ℂ) = ↑(2:ℝ) by simp,←ofReal_exp]
    simp only [sub_im,ofReal_im,one_im,sub_zero,sub_re,ofReal_re,one_re,ne_eq,sub_eq_zero]
    exact ⟨trivial,(Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 2)).ne'⟩
  rcases hx.2.eq_or_lt with h'|h'
  · right
    rw [h',ang_pi,chart,mul_neg_one,show -(2:ℂ) = ↑(-2:ℝ) by simp,←ofReal_exp]
    simp only [sub_im,ofReal_im,one_im,sub_zero,sub_re,ofReal_re,one_re,ne_eq,sub_eq_zero]
    exact ⟨trivial,(Real.exp_lt_one_iff.mpr (by norm_num : (-2:ℝ) < 0)).ne⟩
  left
  have he : (2 * ang x).im = 2 * Real.sin x := by simp [ang,exp_im]
  rw [chart,sub_im,one_im,sub_zero,exp_im,he]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (by have := Real.sin_pos_of_pos_of_lt_pi h h'; positivity)
    (by linarith [Real.sin_le_one x,Real.sin_lt Real.pi_div_two_pos,Real.sin_pi_div_two]))
end Lag
