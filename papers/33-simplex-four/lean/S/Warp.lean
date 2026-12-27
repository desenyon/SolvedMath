module
public import S.Kernel
@[expose] public section
noncomputable section
namespace Four
open Real Set
def wd (a x : ℝ) := low x + a^2*high x
def wx (a x : ℝ) := a+1+(a-1)*cos x
def wy (a x : ℝ) := (a-1)*sin x
def warp (a x : ℝ) := x-2*arctan (wy a x / wx a x)

theorem convex_pos {p a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1-p)*a+p*b := by
  rcases hp.1.eq_or_lt with h|h
  · rw [←h];simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) ha.le) (mul_pos h hb)

theorem wd_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < wd a x := by
  unfold wd
  have := convex_pos (high_mem x) zero_lt_one (pow_pos ha 2)
  linarith [split_add x]

theorem wx_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < wx a x := by
  have h := convex_pos (high_mem x) zero_lt_one ha
  unfold high at h
  unfold wx
  linarith

theorem warp_sq (a x : ℝ) : wx a x^2+wy a x^2 = 4*wd a x := by
  unfold wx wy wd high low
  linear_combination (a-1)^2*sin_sq_add_cos_sq x

theorem warp_diff {a : ℝ} (ha : 0 < a) (x : ℝ) : HasDerivAt (warp a) (a/wd a x) x := by
  have hx : HasDerivAt (wx a) (-(a-1)*sin x) x := by
    simpa only [mul_neg,neg_mul] using!
      (((hasDerivAt_cos x).const_mul (a-1)).const_add (a+1))
  have hy : HasDerivAt (wy a) ((a-1)*cos x) x := (hasDerivAt_sin x).const_mul (a-1)
  have hn := (wx_pos ha x).ne'
  convert (hasDerivAt_id' x).sub (((hy.div hx hn).arctan).const_mul 2) using 1
  · rfl
  change a/wd a x = 1-2*(1/(1+(wy a x/wx a x)^2)*
    (((a-1)*cos x*wx a x-wy a x*(-(a-1)*sin x))/wx a x^2))
  rw [show 1+(wy a x/wx a x)^2 = 4*wd a x/wx a x^2 by
    rw [←warp_sq];field_simp]
  have hd := (wd_pos ha x).ne'
  field_simp
  unfold wx wy wd low high
  linear_combination 2*(a-1)^2*sin_sq_add_cos_sq x
theorem high_warp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    high (warp a x) = a^2*high x / wd a x := by
  have hn := (wx_pos ha x).ne'
  have hd := (wd_pos ha x).ne'
  have ht (q : ℝ) : cos (x-2*arctan q) =
      cos x*(2/(1+q^2)-1)+sin x*(2*q/(1+q^2)) := by
    rw [cos_sub,cos_two_mul,sin_two_mul,sin_arctan,cos_arctan,div_pow,
      sq_sqrt (by positivity)]
    have hs : 2*(q/√(1+q^2))*(1/√(1+q^2)) = 2*q/(1+q^2) := by
      rw [mul_assoc,div_mul_div_comm,←sq,sq_sqrt (by positivity)]
      ring
    rw [hs]
    ring
  rw [high,warp,ht,show 1+(wy a x/wx a x)^2 = 4*wd a x/wx a x^2 by
    rw [←warp_sq];field_simp]
  field_simp
  unfold wd low high wy wx
  linear_combination 2*(a-1)*(a+1+(a-1)*cos x)*sin_sq_add_cos_sq x

theorem mean_warp {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (hg : Continuous g) :
    mean g = mean fun x => g (warp a x) * (a/wd a x) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=2*π)
    (f:=warp a) (f':=fun x => a/wd a x) (fun x _ => warp_diff ha x)
    ((continuous_const.div (show Continuous (wd a) by unfold wd;fun_prop)
      (fun x => (wd_pos ha x).ne')).continuousOn) hg
  rw [show warp a 0 = 0 by simp [warp,wy],show warp a (2*π)=2*π by simp [warp,wy]] at h
  exact congrArg (fun z => z/(2*π)) h.symm
end Four
