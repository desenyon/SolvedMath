module
public import M.Spread

@[expose] public section
noncomputable section
namespace Transposition
open Real MeasureTheory Modulus

def shield (p : ℂ → ℂ) (k : ℝ) (y : ℂ) :=
  2 * mass (variation p) y +
  (2*(exp (-2*k)*energy p + exp (20*k)*energy (variation p))) * wide y

variable {p : ℂ → ℂ} {k : ℝ}

theorem shield_cont (h : Poly p) (k : ℝ) : Continuous (shield p k) := by
  have := h.var.cont
  unfold shield mass wide; fun_prop

theorem shield_pos (p : ℂ → ℂ) (k : ℝ) (y : ℂ) : 0 ≤ shield p k y := by
  have := mass_pos (variation p) y
  have := energy_pos p
  have := energy_pos (variation p)
  have : 0 ≤ wide y := (bell_pos _).le
  unfold shield; positivity

theorem shield_int (h : Poly p) (k : ℝ) : Integrable (shield p k) :=
  (h.var.int.const_mul 2).add (wide_int.const_mul _)

theorem shield_cost (h : Poly p) (hk : 0 < k) :
    exp (2*k) * (∫ y, shield p k y) ≤
       8 * energy p + 10 * exp (22*k) * energy (variation p) := by
  unfold shield
  rw [integral_add (h.var.int.const_mul _) (wide_int.const_mul _),
    integral_const_mul,integral_const_mul,wide_integral]
  have v := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : 2*k ≤ 22*k))
    (energy_pos (variation p))
  have a := congrArg (fun x => x*energy p)
    (show exp (2*k)*exp (-2*k) = 1 by rw [←exp_add]; ring_nf; simp)
  have b := congrArg (fun x => x*energy (variation p))
    (show exp (2*k)*exp (20*k) = exp (22*k) by rw [←exp_add]; ring_nf)
  change exp (2*k) * (2*energy (variation p) + _) ≤ _
  linarith only [a,b,v]

theorem shift_radius {x z w : ℂ} (h : ‖z-x‖^2 ≤ k) (hw : ‖w‖^2 = 2*k) :
    ‖x‖^2 ≤ 2*‖z+w‖^2 + 12*k := by
  have a : ‖x‖ ≤ ‖z+w‖ + (‖z-x‖+‖w‖) := by
    calc
      _ = ‖(z+w)-((z-x)+w)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have b := pow_le_pow_left₀ (norm_nonneg x) a 2
  linarith only [b,h,hw,sq_nonneg (‖z+w‖ - (‖z-x‖+‖w‖)),sq_nonneg (‖z-x‖ - ‖w‖)]

theorem shield_dominates (h : Poly p) (hk : 0 < k) {x y : ℂ}
    (hx : p x = 0) (hd : ‖x‖^2 ≤ 2*‖y‖^2+12*k) :
    mass p y ≤ shield p k y := by
  have h₁ : ‖p y‖ ≤ ‖variation p y‖ + ‖p 0‖ := by
    simpa [variation] using norm_add_le (p y-p 0) (p 0)
  have h₂ : ‖p y‖^2 ≤ 2*‖variation p y‖^2 + 2*‖p 0‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,sq_nonneg (‖variation p y‖-‖p 0‖)]
  have h₃ := mul_le_mul_of_nonneg_left (density_split h hk hx hd) (bell_pos y).le
  rw [←mul_assoc,wide_eq] at h₃
  unfold shield mass
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (bell_pos y).le]

theorem nearby (h : Poly p) (hk : 0 < k) {x z : ℂ}
    (hx : p x = 0) (hd : ‖z-x‖^2 ≤ k) :
    orbit (mass p) √(2*k) z ≤ orbit (shield p k) √(2*k) z := by
  have hc := h.cont
  have hv := shield_cont h k
  apply circleAverage_mono
  · apply ContinuousOn.circleIntegrable'; unfold mass; fun_prop
  · apply ContinuousOn.circleIntegrable'; fun_prop
  intro w hw
  have e : ‖w‖ = √(2*k) := by simpa [Metric.mem_sphere,abs_of_nonneg (sqrt_nonneg _)] using hw
  apply shield_dominates h hk hx
  exact shift_radius hd (by rw [e,sq_sqrt (by positivity)])

end Transposition
