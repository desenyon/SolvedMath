module
public import S.Angle

@[expose] public section
noncomputable section
namespace Four
open Real Finset MeasureTheory
def low (x : ℝ) := (1-cos x)/2
def high (x : ℝ) := (1+cos x)/2
def mean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..2*π, f x) / (2*π)
def beta (i j : ℕ) := mean fun x => low x ^ i * high x ^ j
@[fun_prop] theorem low_ct : Continuous low := by unfold low; fun_prop
@[fun_prop] theorem high_ct : Continuous high := by unfold high; fun_prop

theorem split_add (x : ℝ) : low x + high x = 1 := by unfold low high; ring
theorem split_sub (x : ℝ) : high x - low x = cos x := by unfold low high; ring
theorem split_mul (x : ℝ) : 4*low x*high x = sin x ^ 2 := by
  unfold low high
  nlinarith [sin_sq_add_cos_sq x]

theorem mean_cast (f : ℝ → ℝ) :
    ave (fun x => (f x:ℂ)) = (mean f:ℂ) := by
  unfold ave mean
  rw [intervalIntegral.integral_ofReal]
  push_cast
  rfl

theorem beta_sum (i j : ℕ) : beta (i+1) j + beta i (j+1) = beta i j := by
  unfold beta mean
  rw [←add_div,←intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [pow_succ,pow_succ]
  linear_combination (low x^i * high x^j) * (split_add x)

theorem beta_deriv (i j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => sin y * (low y^i * high y^j))
    ((2*(i:ℝ)+1) * (low x^i*high x^(j+1)) -
      (2*(j:ℝ)+1) * (low x^(i+1)*high x^j)) x := by
  have l : HasDerivAt low (sin x/2) x := by
    simpa [low] using! (((hasDerivAt_cos x).const_sub 1).div_const (2:ℝ))
  have h : HasDerivAt high (-sin x/2) x := by
    simpa [high] using! (((hasDerivAt_cos x).const_add 1).div_const (2:ℝ))
  have a (n : ℕ) (v : ℝ) : (n:ℝ)*v^(n-1)*v=(n:ℝ)*v^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ v n];ring
  convert (hasDerivAt_sin x).mul ((l.pow i).mul (h.pow j)) using 1
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [pow_succ,pow_succ,←split_sub]
  linear_combination
    (-(i:ℝ)*low x^(i-1)*high x^j/2 + (j:ℝ)*low x^i*high x^(j-1)/2) *
      (split_mul x).symm - 2*high x*high x^j*(a i (low x)) + 2*low x*low x^i*(a j (high x))

theorem beta_bal (i j : ℕ) :
    (2*(i:ℝ)+1) * beta i (j+1) = (2*(j:ℝ)+1)*beta (i+1) j := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*π)
    (fun x _ => beta_deriv i j x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    sin_two_pi,sin_zero,zero_mul,zero_mul,sub_zero,sub_eq_zero] at e
  rw [beta,beta,mean,mean,←mul_div_assoc,←mul_div_assoc,e]
end Four
