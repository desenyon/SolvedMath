module
public import L.SpectralTrace

@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory
open scoped ComplexConjugate

theorem ave_conj (g : ℝ → ℂ) : ave (fun x => conj (g x)) = conj (ave g) := by
  simp only [ave, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    integral_conj,map_div₀,map_mul,map_ofNat,conj_ofReal]

theorem spectral_reflect (z : ℂ) (n : ℕ) :
    spectral n (-conj z) = -((-1:ℂ)^n*conj (spectral n z)) := by
  have h (x : ℝ) : ray (-conj z) x ^ n = (-1:ℂ)^n * conj (ray z x ^ n) := by
    rw [map_pow,←mul_pow,ray,ray,cosh_neg,sinh_neg,sinh_conj,cosh_conj,map_div₀,map_sub,
      conj_ofReal,div_neg_eq_neg_div,neg_one_mul]
  simp only [spectral,h,ave_mul,ave_conj,sinh_neg,sinh_conj,map_div₀,div_neg_eq_neg_div,mul_div_assoc]

theorem reflect_ang (x : ℝ) : ang (Real.pi-x) = -conj (ang x) := by
  rw [ang_conj,ang,ang,ofReal_sub,sub_mul,exp_sub,exp_pi_mul_I,neg_div,one_div]

theorem trace_reflect (a : ℝ) (n : ℕ) :
    traceArc (fun z => exp (↑(-a)*z) * spectral n z) =
      (-1)^n * traceArc (fun z => exp (↑a*z) * spectral n z) := by
  let f := fun x => (ang x * (exp (↑(-a)*ang x) * spectral n (ang x))).re
  have h : (fun x => f (Real.pi-x)) = fun x => (-1:ℝ)^n *
      (ang x * (exp (↑a*ang x) * spectral n (ang x))).re := by
    funext x
    unfold f
    rw [reflect_ang,spectral_reflect]
    have he (t : ℝ) (w : ℂ) : t*w.re = (↑t*conj w : ℂ).re := by simp
    rw [he,ofReal_pow]
    simp only [map_mul,conj_ofReal,ofReal_neg,ofReal_one,←exp_conj,neg_mul,neg_neg,mul_neg]
    congr 1
    ring
  have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi) f Real.pi
  rw [h,sub_zero,sub_self,intervalIntegral.integral_const_mul] at e
  unfold traceArc
  rw [←mul_div_assoc,e]
end Lag
