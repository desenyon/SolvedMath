module
public import L.Small
@[expose] public section
noncomputable section
namespace Lag.Cert
open Set Divided

def lowV (u x : ℝ) := u/16+3*sine u x
def smallRule (u x t : ℝ) :=
  appraisal u x t (rho u x) (alpha u x/8) (lowV u x+(5/2)*t*(1-t)) (smallJet u x t)

def PointRule (p b v : ℝ) := ∀ l ∈ Icc (0:ℝ) 1,
  0 < (fabric p l b).re ∧ 0 < (back fabric p l b).re ∧
    Check (productZ fabric p l) (p/8) l b (allowance v l)

theorem use_small {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
    (h : ∀ t ∈ Icc (0:ℝ) 1, smallRule (meridian p b ^ 2) (b^2) t) :
    PointRule p b (lowV (meridian p b ^ 2) (b^2)) := by
  intro l hl
  have ht : l^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hl.1 hl.2⟩
  exact appraisal.prove (by rw [←mul_div_assoc,←(fabric_params hp hb).1])
    (small_mark hp hb l) (h _ ht)

theorem core_rule (h : ∀ u ∈ Icc (0:ℝ) 9, ∀ x ∈ Ioo 0 (Real.pi^2), ∀ t ∈ Icc 0 1,
    smallRule u x t)
    (k : ∀ p ∈ Ioo (-1) 1, ∀ b ∈ Ioo 0 Real.pi, 3 < |meridian p b| → ∃ v, PointRule p b v) :
    FabricTest := by
  intro p hp b hb
  rcases le_or_gt |meridian p b| 3 with ha|ha
  · refine ⟨_,use_small hp hb (h _ ⟨sq_nonneg _,?_⟩ _ ⟨sq_pos_of_pos hb.1,?_⟩)⟩
    · rw [←sq_abs];nlinarith [abs_nonneg (meridian p b)]
    exact (sq_lt_sq₀ hb.1.le Real.pi_pos.le).mpr hb.2
  exact k p hp b hb ha
end Lag.Cert
