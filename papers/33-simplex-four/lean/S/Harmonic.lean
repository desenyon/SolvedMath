module
public import S.Reduction

@[expose] public section
noncomputable section
namespace Four
open Real Set

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  apply Complex.ofReal_injective
  rw [←mean_cast,ave_const]

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) :
    mean (fun x => a*f x) = a*mean f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem mean_swap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (mean fun x => mean (f x)) = mean fun y => mean fun x => f x y := by
  apply Complex.ofReal_injective
  simpa only [mean_cast] using ave_swap (fun x y => (f x y:ℂ))
    (Complex.continuous_ofReal.comp hf)

theorem sin_mem (x : ℝ) : sin x^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [sin_sq_add_cos_sq x]⟩

theorem bal_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (mean fun x => (low x*a + high x*b)⁻¹) = (√(a*b))⁻¹ := by
  let k := √(a/b)
  have hk : 0 < k := by unfold k;positivity
  have h2 : k^2 = a/b := sq_sqrt (by positivity)
  have hn (x) : 0 < low x*a+high x*b := by
    rw [show low x = 1-high x by linarith [split_add x]]
    exact convex_pos (high_mem x) ha hb
  have hc : Continuous fun x => (low x*a + high x*b)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (hn x).ne'
  rw [mean_warp hk _ hc,←mean_const (√(a*b))⁻¹]
  congr 1
  funext x
  have e : low (warp k x) * a + high (warp k x) * b = a/wd k x := by
    rw [show low (warp k x) = 1-high (warp k x) by linarith [split_add (warp k x)],high_warp hk]
    have := wd_pos hk x
    field_simp
    unfold wd
    rw [h2]
    field_simp
    linear_combination b*split_add x
  rw [e,inv_div]
  have es : √(a*b) = a/k := by
    rw [show a*b=(a/k)^2 by rw [div_pow,h2];field_simp, sqrt_sq (by positivity)]
  rw [es,inv_div]
  have := wd_pos hk x
  field_simp

def bridge (y v u : ℝ) :=
  (1-y/2)*√((1-u)*(1-v*u))+(y/2)*(1+v*u)
def harmonic (y v u : ℝ) := (√((1-v*u)*bridge y v u))⁻¹

theorem bridge_pos {y v u : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : small u) : 0 < bridge y v u := by
  have h1 : 0 < 1-u := by linarith [hu.2]
  have h2 := small_pos hv hu
  have h3 := mul_nonneg hv.1 hu.1
  exact convex_pos (p:=y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (sqrt_pos.mpr (mul_pos h1 h2)) (show 0 < 1+v*u by linarith)

theorem harmonic_change {y u : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hu : small u) :
    (mean fun x => term y (high x) u) = mean fun x => harmonic y (low x) u := by
  let k := (√(1-u))⁻¹
  have ht : 0 < 1-u := by linarith [hu.2]
  have hk : 0 < k := by unfold k;positivity
  have hc : Continuous (fun x => term y (high x) u) := by
    unfold term
    apply Continuous.inv₀
    · unfold radicand;fun_prop
    · exact fun x => (sqrt_pos.mpr (radicand_pos hy (high_mem x) hu)).ne'
  rw [mean_warp hk _ hc]
  congr 1
  funext x
  let D := 1-low x*u
  have hd : 0 < D := small_pos (low_mem x) hu
  have hsq : k^2=(1-u)⁻¹ := by unfold k;rw [inv_pow,sq_sqrt ht.le]
  have hw : wd k x = D/(1-u) := by
    rw [wd,hsq]
    unfold D
    field_simp
    linear_combination split_add x
  have hq : high (warp k x) = high x/D := by rw [high_warp hk,hw,hsq];field_simp
  have hj : k/wd k x = √(1-u)/D := by
    rw [hw]
    unfold k
    field_simp
    rw [sq_sqrt ht.le]
  have he : radicand y (high x/D) u = (1-u)/D * bridge y (low x) u := by
    have e : 1-high x/D*u = (1-u)/D := by
      field_simp
      unfold D
      linear_combination -u*split_add x
    rw [radicand,e,sqrt_div ht.le,bridge,sqrt_mul ht.le]
    change _ = (1-u)/D * ((1-y/2)*(√(1-u)*√D)+_)
    have h2 : 1+(1-2*(high x/D))*u = (1-u)/D*(1+low x*u) := by
      field_simp
      unfold D
      linear_combination -2*u*split_add x
    rw [h2]
    have eq : (1-u)/D*(√(1-u)*√D)=(1-u)*(√(1-u)/√D) := by
      field_simp;rw [sq_sqrt hd.le]
    linear_combination -(1-y/2)*eq
  rw [hq,hj,term,he,sqrt_mul (by positivity),sqrt_div ht.le,harmonic,sqrt_mul hd.le]
  have hb := bridge_pos hy (low_mem x) hu
  change _ = (√D*√(bridge y (low x) u))⁻¹
  field_simp
  rw [sq_sqrt hd.le]

end Four
