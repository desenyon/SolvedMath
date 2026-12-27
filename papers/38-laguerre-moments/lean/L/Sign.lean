module
public import L.Ellipse
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Finset

variable {h s d c a u : ℝ}
theorem positive_phase (hp : 0 < h) (e : d^2+s^2=1)
    (hu : 0 < Real.cos u) (hy : h*s*c = u) (hs : s = h * Real.tan u) :
    ∃ r : ℝ, 0 < r ∧ exp (↑(2*c)*(site h s d)) * ratio h s d = ↑r := by
  have hn := gap_pos hp e
  have hx : (↑(2*c):ℂ)*site h s d = ↑(c*(√(1+h^2)*d-1)) + u*I := by
    rw [←hy,site];push_cast;ring
  refine ⟨Real.exp (c*(√(1+h^2)*d-1)) * (h / Real.cos u) / (√(1+h^2)-d), by positivity,?_⟩
  rw [hx,exp_add,exp_mul_I,ratio,←mul_div_assoc]
  rw [ofReal_div,ofReal_mul (Real.exp _) _,ofReal_exp]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [Real.tan_eq_sin_div_cos] at hs
  rw [hs,←Complex.ofReal_cos,←Complex.ofReal_sin]
  apply Complex.ext <;> simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,
    I_re,I_im,ofReal_re,ofReal_im,mul_zero,add_zero,sub_zero,mul_one] <;> field_simp
  · linear_combination h * Real.sin_sq_add_cos_sq u
  · ring

theorem wind_factor (x : ℝ) (k : ℕ) (hp : 0 < h) (e : d^2+s^2=1)
    (hn : site h s d ≠ 0) :
    wind x (site h s d) k * ratio h s d =
      (exp (x * site h s d) * ratio h s d) *
      ((exp (x * site h s d) * ratio h s d)^2)^k := by
  rw [wind,ellipse_ratio hp e hn,←pow_mul,←pow_mul,←pow_succ',mul_pow,←Complex.exp_nat_mul]
  push_cast
  rw [pow_succ,mul_assoc]
  ring_nf

theorem Turn.ellipse_sign (t : Turn c a) (hu : u ∈ Ioo 0 a)
    (e : d^2 + reach c u^2=1) (J : Finset ℕ) (p : ℕ → ℝ)
    (ht : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑ k ∈ J, p k * x^k) :
    ∃ l : ℝ, 0 ≤ l ∧
      (∑ k ∈ J, (p k:ℂ) * wind (2*c) (site (height c u) (reach c u) d) k) *
        ratio (height c u) (reach c u) d = ↑l := by
  have hp := t.height_pos (Ioo_subset_Icc_self hu)
  have hn := (ellipse_upper hp (t.reach_mem hu).1.le e).ne
  obtain ⟨r,hr,he⟩ := positive_phase hp e (t.cosine (Ioo_subset_Icc_self hu))
    (t.shape hu).1 (t.shape hu).2
  refine ⟨r * ∑ k ∈ J, p k * (r^2)^k, mul_nonneg hr.le (ht _ (sq_nonneg _)),?_⟩
  rw [sum_mul,ofReal_mul,ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,wind_factor (2*c) i hp e hn,he,ofReal_mul,ofReal_pow,ofReal_pow]
  ring
end Lag
