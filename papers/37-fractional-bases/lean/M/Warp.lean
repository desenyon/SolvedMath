module
public import M.Functions

@[expose] public section
noncomputable section
namespace Modulus
open Real

def rise (x t : ℝ) := exp (x/(1+x)*t)/(1+x)
def warpSlope (x : ℝ) := x * rise x (1/x)
def warp (x t : ℝ) := if t ≤ 1/x then rise x t else warpSlope x * t

variable {x s t : ℝ}
theorem rise_pos (hx : 0 < x) (t : ℝ) : 0 < rise x t := by unfold rise; positivity
theorem warpSlope_pos (hx : 0 < x) : 0 < warpSlope x := mul_pos hx (rise_pos hx _)
theorem warp_pos (hx : 0 < x) (t : ℝ) : 0 < warp x t := by
  unfold warp
  split
  · exact rise_pos hx _
  next h => exact mul_pos (warpSlope_pos hx) (lt_trans (by positivity) (lt_of_not_ge h))

theorem warp_left (ht : t ≤ 1/x) : warp x t = rise x t := ite_eq_left ht

theorem warp_right (hx : 0 < x) (ht : 1/x ≤ t) : warp x t = warpSlope x * t := by
  rcases ht.eq_or_lt with e|e
  · subst t; rw [warp_left le_rfl,warpSlope]; field_simp
  exact ite_eq_right e.not_ge

theorem warp_cont (hx : 0 < x) : Continuous (warp x) := by
  apply Continuous.if_le (by unfold rise; fun_prop) (by fun_prop) continuous_id continuous_const
  intro t ht
  change t = 1/x at ht
  subst t
  unfold warpSlope
  field_simp

theorem rise_ratio (hx : 0 < x) (hs : s ≤ t) (ht : t ≤ 1/x+1) (hn : 0 ≤ t) :
    rise x t * s ≤ rise x s * t := by
  let a := x/(1+x)
  have ha : a*t ≤ 1 := by
    unfold a
    field_simp at ht ⊢
    linarith
  have hm : s ≤ exp (a*s-a*t)*t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_right (add_one_le_exp (a*s-a*t)) hn]
  rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)] at hm
  change exp (a*t)/(1+x)*s ≤ exp (a*s)/(1+x)*t
  field_simp
  linarith

theorem warpSlope_le_warp (hx : 0 < x) (t : ℝ) : warpSlope x * t ≤ warp x t := by
  rcases le_total t (1/x) with h|h
  · rw [warp_left h,warpSlope]
    have hh := rise_ratio hx h (by linarith) (by positivity)
    field_simp at hh
    linarith
  exact (warp_right hx h).symm.le

theorem rise_le_warp (hx : 0 < x) (ht : t ≤ 1/x+1) : rise x t ≤ warp x t := by
  rcases le_total t (1/x) with h|h
  · exact (warp_left h).symm.le
  rw [warp_right hx h,warpSlope]
  have hh := rise_ratio hx h ht (le_trans (by positivity) h)
  field_simp at hh
  linarith

theorem warp_ratio (hx : 0 < x) (h : s ≤ t) (hs : 0 ≤ s) :
    warp x t * s ≤ warp x s * t := by
  rcases le_total t (1/x) with ht|ht
  · rw [warp_left ht,warp_left (h.trans ht)]
    exact rise_ratio hx h (by linarith) (hs.trans h)
  rw [warp_right hx ht,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (warpSlope_le_warp hx _) (hs.trans h)

end Modulus
