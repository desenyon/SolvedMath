module
public import M.Anchor

@[expose] public section
noncomputable section
namespace Modulus.Cert.Anchor
open Real
variable (A : Anchor) (h : A.Valid)
include h

theorem pos_x : (0:ℝ) < A.x := by exact_mod_cast h.1

theorem slope_box : (A.ml:ℝ) ≤ slope A.x ∧ slope A.x ≤ (A.mu:ℝ) := by
  have hx := A.pos_x h
  obtain ⟨_,_,_,_,_,hl,hu,hd,_⟩ := id h
  have hz : 0 ≤ (A.zl:ℝ) := by exact_mod_cast hl
  have hh : 0 ≤ 1-(A.zu:ℝ) := sub_nonneg.mpr (by exact_mod_cast hu.le)
  have hk : 0 ≤ (A.x:ℝ)-A.du := sub_nonneg.mpr (by exact_mod_cast hd)
  have ht := tilt_pos hx
  have hw := sub_pos.mpr (tilt_lt hx)
  have he := A.tilt_box h
  have ec := A.cost_box h
  have hf := hz.trans he.1
  have hp := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hf) hw.le
  unfold slope ml mu
  push_cast
  constructor
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he.1 (by norm_num))
      (sub_le_sub_left he.2 1) hh (by positivity)) ec.1 hk hp
  · have hh' : 0 ≤ 1-(A.zl:ℝ) := hw.le.trans (sub_le_sub_left he.1 1)
    have hz' := ht.trans_le he.2
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he.2 (by norm_num))
      (sub_le_sub_left he.1 1) hw.le (by positivity)) ec.2 (cost_pos hx).le (by positivity)

theorem rate_max : log (rate A.x) ≤ (A.lr:ℝ) := by
  obtain ⟨_,_,_,_,_,_,hu,_,hl⟩ := id h
  have he := above hl
  push_cast at he
  apply le_trans _ he
  have ht := A.tilt_box h
  have hx := A.pos_x h
  have hz : (A.zu:ℝ) < 1 := by exact_mod_cast hu
  apply log_le_log (rate_pos hx)
  rw [rate,div_le_div_iff₀ (sub_pos.mpr (tilt_lt hx)) (sub_pos.mpr hz)]
  linarith [ht.2]

theorem ordinate_min : (A.floorO:ℝ) ≤ ordinate A.x := by
  have hx := A.pos_x h
  have he := (A.tilt_box h).1
  have hz := tilt_lt hx
  have hb := mul_le_mul (sub_le_sub_left he 1) (A.cost_box h).2
    (cost_pos hx).le (by linarith)
  unfold floorO ordinate
  push_cast
  linarith [A.phi_le h]

theorem price (s : ℚ) : (A.floorPay s:ℝ) ≤ payment A.x s := by
  unfold floorPay payment
  push_cast
  apply add_le_add (A.ordinate_min h)
  have hx := A.pos_x h
  have hs : 0 ≤ slope A.x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tilt_pos hx).le)
      (sub_pos.mpr (tilt_lt hx)).le) (cost_pos hx).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left (A.rate_max h) (s:ℝ)) hs)
  rcases le_total (0:ℝ) (s-A.lr) with e|e
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (A.slope_box h).1 e)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right (A.slope_box h).2 e)

end Modulus.Cert.Anchor
