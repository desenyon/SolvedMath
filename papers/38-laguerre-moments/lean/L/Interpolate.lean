module
public import L.WingEval
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Divided

def rowZ (w : ℝ) (v : Trio) := (v.2.1:ℂ)+I*w*v.2.2
def entry (u v w x c h : ℝ) := rowZ w (solve u v (w^2) x c h)

variable {b : ℝ} (hb : 0 < b)
include hb

theorem entry_eq (u v w c h : ℝ) {z : ℂ} (hz : z^2 = u+I*w*v) :
    ↑(c*Real.cos b + h*Real.sinc b:ℝ) + (z^2+↑(b^2:ℝ))*entry u v w (b^2) c h =
      c*cosh z + h*kernelZ z := by
  have he : (0:ℂ) = ((b:ℂ)*I)^2+↑(b^2:ℝ) := by rw [mul_pow,I_sq,ofReal_pow];ring
  have hx := as_formula u v w _ c h he (Or.inl rfl)
  have hg : kernelZ (b*I) = ↑(Real.sinc b) := by
    rw [kernelZ_eq (mul_ne_zero (ofReal_ne_zero.mpr hb.ne') I_ne_zero),sinh_mul_I,
      Real.sinc_of_ne_zero hb.ne',ofReal_div,ofReal_sin,mul_div_mul_right _ _ I_ne_zero]
  simp only [Divided.read,zero_mul,add_zero,hg,cosh_mul_I,←ofReal_cos,←ofReal_mul,←ofReal_add] at hx
  rw [←hx]
  exact as_formula u v w (b^2) c h rfl (Or.inr hz)

theorem planes {q A E B F : ℝ} (h : raw q A E B F (b*I) = 0) :
    1+(A+B)*Real.cos b-b^2*(E-F)*Real.sinc b = 0 ∧
    q+(E+F)*Real.cos b+(A-B)*Real.sinc b = 0 := by
  have he : Real.sin b = b*Real.sinc b := by
    rw [Real.sinc_of_ne_zero hb.ne',mul_div_cancel₀ _ hb.ne']
  rw [raw,line,line,←neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg,←ofReal_cos,←ofReal_sin,he] at h
  have hr := congrArg re h
  have hi := congrArg im h
  simp [-ofReal_cos] at hr hi
  constructor
  · linear_combination hr
  apply (mul_eq_zero.mp (show b*(q+(E+F)*Real.cos b+(A-B)*Real.sinc b) = 0 from ?_)).resolve_left hb.ne'
  linear_combination hi

def blend (A E B F S : ℝ) (z c s : ℂ) :=
  line A E z*(c+z*s)+line B F z*(c-z*s)+↑((E-F)*S:ℝ)

theorem interpolation {q A E B F : ℝ} (h : raw q A E B F (b*I) = 0)
    {u v w : ℝ} {z : ℂ} (hz : z^2 = u+I*w*v) :
    raw q A E B F z = (z^2+↑(b^2:ℝ))*blend A E B F (Real.sinc b) z
      (entry u v w (b^2) 1 0) (entry u v w (b^2) 0 1) := by
  obtain ⟨h₁,h₂⟩ := planes hb h
  have hr := congrArg ofReal h₁
  have hi := congrArg ofReal h₂
  have hc := entry_eq hb u v w 1 0 hz
  have hs := entry_eq hb u v w 0 1 hz
  simp only [one_mul,zero_mul,zero_add,add_zero,ofReal_one,ofReal_zero] at hc hs
  rw [raw,blend,line,line,←cosh_add_sinh,←cosh_sub_sinh]
  simp only [ofReal_sub,ofReal_add,ofReal_mul,ofReal_pow,ofReal_one,ofReal_zero] at hr hi hc hs ⊢
  linear_combination hr + z*hi - (↑A+E*z+(↑B+F*z))*hc -
    (↑A+E*z-(↑B+F*z))*z*hs - (↑A+E*z-(↑B+F*z))*kernelZ_sinh z
end Lag.Wide
