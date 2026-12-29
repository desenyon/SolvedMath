module
public import E.Short

@[expose] public section
noncomputable section
namespace Expo
open Real
variable {x y v a b t r : ℝ}

theorem small_tail (hx : 1000 ≤ x) : exp (-(x/2)) ≤ 1/(x^2*(x*x)^2) := by
  have p : 0 < x := by linarith
  have e : x ≤ exp (x/12) := by
    have d := pow_le_pow_left₀ (show 0 ≤ x/24+1 by positivity) (add_one_le_exp (x/24)) 2
    rw [pow_two (exp _),← exp_add,show x/24+x/24=x/12 by ring] at d
    nlinarith [mul_le_mul_of_nonneg_right hx p.le]
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h := pow_le_pow_left₀ p.le e 6
  rw [← exp_nat_mul,show ((6:ℕ):ℝ)*(x/12)=x/2 by push_cast;ring] at h
  exact le_trans (by ring_nf;exact le_rfl) h

theorem fallback (hx : 1000 ≤ x) (ht : x ≤ t) (ha : x/2 ≤ a)
    (hv : t*v = a) (hr : (1-v)^2 ≤ r) :
    exp (-a) ≤ 1/x^2*r + exp (1/x-t) := by
  have px : 0 < x := by linarith
  have pt : 0 < t := px.trans_le ht
  have pos := (sq_nonneg _).trans hr
  by_cases top : t-1/x ≤ a
  · exact le_add_of_nonneg_of_le (by positivity) (exp_le_exp.mpr (by linarith))
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  by_cases u : v ≤ 1/2
  · have h : 1/x^2 ≤ r := by
      have q : 1/x^2 ≤ 1/4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith
      nlinarith [sq_nonneg (v-1/2)]
    apply (exp_le_exp.mpr (neg_le_neg ha)).trans
    have b : 1/(x*x)^2 ≤ r := (one_div_le_one_div_of_le (by positivity : 0 < x^2)
      (pow_le_pow_left₀ px.le (by nlinarith : x ≤ x*x) 2)).trans h
    exact (small_tail hx).trans (by rw [← one_div_mul_one_div];gcongr)
  have q : 1/(t*x) ≤ 1-v := by
    have a1 : 1/x ≤ t*(1-v) := by linarith
    rw [← div_div,div_le_iff₀ px]
    rw [div_le_iff₀ pt]
    rw [div_le_iff₀ px] at a1
    linarith
  have z : 1/(t*x)^2 ≤ r := by
    rw [← one_pow 2,← div_pow]
    exact (pow_le_pow_left₀ (by positivity) q 2).trans hr
  apply (exp_le_exp.mpr (show -a ≤ -(t/2) by nlinarith)).trans
  apply (small_tail (hx.trans ht)).trans
  rw [← one_div_mul_one_div]
  have e : 1/(t*t)^2 ≤ r := (one_div_le_one_div_of_le (by positivity : 0 < (t*x)^2)
    (by gcongr)).trans z
  exact mul_le_mul (by gcongr) e (by positivity) (by positivity)

theorem logarithmic {j : ℕ} (_hy : 0 ≤ y) (uy : y ≤ 1/2)
    (h : j*y ≤ b*(1-y)) : exp (-b) ≤ (1-y)^j := by
  have p : 0 < 1-y := by linarith
  rw [← le_log_iff_exp_le (by positivity),Real.log_pow]
  have a := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at a
  have m := mul_le_mul_of_nonneg_left a p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne',mul_one] at m
  apply le_of_mul_le_mul_left _ p
  linarith only [h,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) j)]
