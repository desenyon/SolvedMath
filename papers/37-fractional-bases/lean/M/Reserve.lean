module
public import M.Growth

@[expose] public section
noncomputable section
namespace Bases
open Real Modulus

def cutoff : ℝ := exp 1000000
def tiny : ℝ := 1/(10^20*cutoff)
def edge : ℝ := 1/(10^12*cutoff)
def level : ℝ := 1 - 1/10^16

theorem cutoff_one : 1 ≤ cutoff := one_le_exp (by norm_num)
theorem cutoff_pos : 0 < cutoff := lt_of_lt_of_le zero_lt_one cutoff_one
theorem edge_pos : 0 < edge := by have := cutoff_pos; unfold edge; positivity
theorem tiny_pos : 0 < tiny := by have := cutoff_pos; unfold tiny; positivity
theorem edge_scaled : edge * cutoff = 1/10^12 := by
  unfold edge
  have := cutoff_pos
  field_simp
theorem edge_le : edge ≤ 1/10^12 := by
  rw [←edge_scaled]
  exact le_mul_of_one_le_right edge_pos.le cutoff_one

variable {s r t : ℝ}
theorem reserve (hr : 0 < r) (hs : 0 ≤ s) (h : s ≤ 2*r) :
    log (1+2*s)-8 ≤ lower r := by
  have ha : log (1+2*s) ≤ log (4*(1+r)) :=
    log_le_log (by positivity) (by linarith)
  rw [log_mul (by norm_num) (by positivity)] at ha
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    log_nonneg (show 1 ≤ 1+r by linarith),growth hr]

theorem reserve_large (hr : 0 < r) (hs : 1000 ≤ s) (h : s ≤ 2*r) :
    log (1+2*s) ≤ lower r := by
  have hs' : 0 < s := by linarith
  have h3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have h4 : exp 4 ≤ 81 := by
    rw [show (4:ℝ) = ↑(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le h3.le 4).trans (by norm_num)
  have he := log_le_log (show 0 < (1+2*s)*exp 4 by positivity)
    (show (1+2*s)*exp 4 ≤ (1+r)^2 by
      have : 500 ≤ r := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1+2*s by positivity)])
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at he
  push_cast at he
  linarith [growth hr]

theorem reserve_huge (hr : 0 < r) (hs : cutoff ≤ s) (h : s ≤ 2*r) :
    log (1+2*s) + 100000 ≤ lower r := by
  have hs' : 0 < s := cutoff_pos.trans_le hs
  have a := log_le_log cutoff_pos (show cutoff ≤ 2*(1+r) by linarith)
  rw [cutoff, log_exp,log_mul (by positivity) (by positivity)] at a
  have b := log_le_log (show 0 < 1+2*s by positivity)
    (show 1+2*s ≤ 4*(1+r) by linarith)
  rw [log_mul (by positivity) (by positivity)] at b
  linarith [growth hr,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem weak_cost (hr : 0 < r) (hs : 0 ≤ s) (h : s ≤ 2*r)
    (ht : 0 ≤ t) (a : t ≤ 2*edge*s) (b : t ≤ 2*edge*s^2) :
    2*log (1+t) ≤ lower r := by
  have h₁ := log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  have h₂ := a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left edge_le (by norm_num : (0:ℝ) ≤ 2)) hs)
  rcases le_total r (1/10) with e|e
  · have h₃ := b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left edge_le (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg s))
    nlinarith [small_lower hr e,pow_le_pow_left₀ hs h 2]
  rcases le_total r 100 with f|f
  · linarith [lower_plateau e]
  have h₃ : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = ↑(2:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 2).trans
      (by norm_num)
  have he := log_le_log (show 0 < (1+t)*exp 2 by positivity)
    (show (1+t)*exp 2 ≤ 1+r by
      nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+t by positivity)])
  rw [log_mul (by positivity) (by positivity),log_exp] at he
  linarith [growth hr]

end Bases
