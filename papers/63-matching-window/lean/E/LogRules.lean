module
public import E.TripleFee

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {n s a b : ℝ}

theorem log_tangent (p : 0 < a) (q : 0 < b) :
    log a - log b ≤ (a-b)/b := by
  rw [sub_div,div_self q.ne',← log_div p.ne' q.ne']
  exact log_le_sub_one_of_pos (div_pos p q)

theorem root_step (sp : 1 ≤ s) :
    1/(4*s*√s) ≤ 1/√s - 1/√(s+1) ∧
    1/√s - 1/√(s+1) ≤ 1/s := by
  have p : 0 < s := by linarith
  have q := sqrt_pos.mpr p
  have y := sqrt_pos.mpr (by linarith : 0 < s+1)
  have t := sqrt_le_sqrt (show s ≤ s+1 by linarith)
  have j : 1 ≤ √s := by rw [le_sqrt (by norm_num) p.le];linarith
  have e : 1/√s - 1/√(s+1) = 1/((√(s+1)+√s)*√s*√(s+1)) := by
    field_simp
    nlinarith only [sq_sqrt p.le,sq_sqrt (by linarith : 0 ≤ s+1)]
  have g := mul_le_mul_of_nonneg_right t y.le
  have b := mul_le_mul_of_nonneg_left t q.le
  rw [e]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    apply le_trans (b:= (2*(s+1))*√s)
    · linarith only [mul_le_mul_of_nonneg_right g q.le,
        congrArg (· * √s) (sq_sqrt (by linarith : 0 ≤ s+1))]
    exact mul_le_mul_of_nonneg_right (by linarith) q.le
  apply one_div_le_one_div_of_le p
  have f : s ≤ √s*√(s+1) := by nlinarith only [b,sq_sqrt p.le]
  rw [mul_assoc]
  exact f.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem exp_tangent (b : ℝ) : exp b ≤ 1+b*exp b := by
  have z := mul_le_mul_of_nonneg_right (add_one_le_exp (-b)) (exp_pos b).le
  rw [← exp_add,neg_add_cancel,exp_zero] at z
  linarith

theorem exp_short (p : 0 ≤ b) (q : b ≤ 1/2) : exp b ≤ 1+b+2*b^2 := by
  have a : exp b ≤ 2 := by nlinarith [exp_tangent b,exp_pos b]
  have t : exp b ≤ 1+2*b := by nlinarith [exp_tangent b]
  nlinarith [exp_tangent b]

theorem exp_ratio {u v : ℝ} (h : u-v ≤ b) : exp u ≤ exp b * exp v := by
  rw [← exp_add,exp_le_exp]
  linarith
