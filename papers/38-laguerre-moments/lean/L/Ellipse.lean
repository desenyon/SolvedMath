module
public import L.Weighted
public import L.Phase
@[expose] public section
noncomputable section
namespace Lag
open Complex

def site (h s d : ℝ) : ℂ :=
  ((↑(√(1+h^2)*d-1):ℂ) + ↑(h*s)*I)/2
def direction (h s d : ℝ) : ℂ :=
  ((↑(h*d):ℂ) + ↑(√(1+h^2)*s)*I)/2
def ratio (h s d : ℝ) : ℂ :=
  ((h:ℂ)-s*I) / ↑(√(1+h^2)-d)

variable {h s d : ℝ}
theorem root_large (hp : 0 < h) : 1 < √(1+h^2) := by
  simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 < 1+h^2 by nlinarith)

theorem gap_pos (hp : 0 < h) (e : d^2+s^2 = 1) : 0 < √(1+h^2)-d := by
  nlinarith [root_large hp,sq_nonneg s]

theorem ellipse_first (hp : 0 < h) (e : d^2+s^2 = 1) :
    site h s d * ratio h s d = direction h s d := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+h^2)
  have hn := (ofReal_ne_zero.mpr (gap_pos hp e).ne')
  unfold ratio site direction
  field_simp
  apply Complex.ext <;> simp <;> [linear_combination h * e; linear_combination -s * hs]

theorem ellipse_second (hp : 0 < h) (e : d^2+s^2 = 1) :
    direction h s d * ratio h s d = site h s d + 1 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+h^2)
  have hn := (ofReal_ne_zero.mpr (gap_pos hp e).ne')
  unfold ratio site direction
  field_simp
  apply Complex.ext <;> simp <;> [linear_combination √(1+h^2) * e - d * hs; ring]

theorem ellipse_ratio (hp : 0 < h) (e : d^2+s^2 = 1) (hn : site h s d ≠ 0) :
    1 / site h s d + 1 = ratio h s d ^ 2 := by
  apply mul_left_cancel₀ hn
  rw [sq,←mul_assoc,ellipse_first hp e,ellipse_second hp e]
  field_simp
  ring

theorem ellipse_upper (hp : 0 < h) (hs : 0 ≤ s) (e : d^2+s^2=1) :
    Upper (site h s d) := by
  rcases hs.eq_or_lt with rfl|h'
  · right
    simp [site]
    have h := root_large hp
    rcases (show d = -1 ∨ d = 1 by simp at e; exact e.symm) with rfl|rfl <;> nlinarith
  · left
    simp [site]
    positivity
end Lag
