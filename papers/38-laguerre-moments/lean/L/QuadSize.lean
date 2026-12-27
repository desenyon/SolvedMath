module
public import L.Factors
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Lift

def quadA (u x c w : ℝ) :=
  |u| ≤ 9 ∧ |x| ≤ 10 ∧ |c| ≤ 9 ∧ |w| ≤ 10 ∧ |u*c| ≤ 19/2
def quadD (U X C W H : ℝ) :=
  |U| ≤ 5 ∧ |X| ≤ 2 ∧ |C| ≤ 5 ∧ |W| ≤ 2 ∧ |H| ≤ 5
def quadBound (u x c w j r : DR) :=
  quadA u.v x.v c.v w.v ∧ quadD u.w x.w c.w w.w (u*c).w ∧
    |j.v| ≤ 4 ∧ |j.w| ≤ 4 ∧ |r.v| ≤ 4 ∧ |r.w| ≤ 4

theorem quad_norm (y : Quad) (B : ℝ) :
    ‖y‖ ≤ B ↔ (|y.1.1| ≤ B ∧ |y.1.2| ≤ B) ∧ (|y.2.1| ≤ B ∧ |y.2.2| ≤ B) := by
  simp [norm_prod_le_iff,Real.norm_eq_abs]

theorem op_bound' {u x c w : ℝ} (h : quadA u x c w) (b : Bool) :
    ‖op b u x c w‖ ≤ 41/2 := by
  obtain ⟨hu,hx,hc,hw,hh⟩ := h
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (quad_norm y _).mp le_rfl
  have e {r t B : ℝ} (ha : |r| ≤ B) (hb : |t| ≤ ‖y‖) : |r*t| ≤ B*‖y‖ := by
    rw [abs_mul];exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hz := norm_nonneg y
  rw [quad_norm]
  change ( |(block b u x c w y).1.1| ≤ _ ∧ |(block b u x c w y).1.2| ≤ _) ∧
    |(block b u x c w y).2.1| ≤ _ ∧ |(block b u x c w y).2.2| ≤ _
  cases b <;> simp only [block,Bool.false_eq_true,↓reduceIte]
  · refine ⟨⟨(abs_sub _ _).trans ?_,(abs_add_le _ _).trans ?_⟩,
      (abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
    · linarith [e hx h₂]
    · linarith [e hu h₂]
    · apply (add_le_add (abs_sub _ _) h₂).trans
      linarith [e hc h₃,e hw h₄]
    linarith [e hh h₄]
  refine ⟨⟨(abs_sub _ _).trans ?_,(abs_add_le _ _).trans ?_⟩,
    (abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
  · linarith [e hu h₁,e hx h₂]
  · linarith
  · apply (add_le_add (abs_sub _ _) h₂).trans
    linarith [e hh h₃,e hw h₄]
  linarith [e hc h₄]

theorem opD_bound {u x c w H : ℝ} (h : quadD u x c w H) (b : Bool) :
    ‖opD b u x c w H‖ ≤ 7 := by
  obtain ⟨hu,hx,hc,hw,hh⟩ := h
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (quad_norm y _).mp le_rfl
  have e {r t B : ℝ} (ha : |r| ≤ B) (hb : |t| ≤ ‖y‖) : |r*t| ≤ B*‖y‖ := by
    rw [abs_mul];exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hz := norm_nonneg y
  rw [quad_norm]
  change ( |(blockD b u x c w H y).1.1| ≤ _ ∧ |(blockD b u x c w H y).1.2| ≤ _) ∧
    |(blockD b u x c w H y).2.1| ≤ _ ∧ |(blockD b u x c w H y).2.2| ≤ _
  cases b <;> simp only [blockD,Bool.false_eq_true,↓reduceIte,abs_zero,abs_neg]
  · refine ⟨⟨?_,?_⟩,(abs_sub _ _).trans ?_,?_⟩
    · linarith [e hx h₂]
    · linarith [e hu h₂]
    · linarith [e hc h₃,e hw h₄]
    linarith [e hh h₄]
  refine ⟨⟨(abs_sub _ _).trans ?_,?_⟩,(abs_sub _ _).trans ?_,?_⟩
  · linarith [e hu h₁,e hx h₂]
  · linarith
  · linarith [e hh h₃,e hw h₄]
  linarith [e hc h₄]
end Lag.Pack
