module
public import J.Bounds

@[expose] public section
noncomputable section
namespace Web
open Real

theorem log_hi {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    log (1-x) ≤ -x - x^2/2 := by
  have h := advance (u := fun y => -y - y^2/2 - log (1-y)) hx (by
    intro y hy
    have hp := sub_pos.mpr (hy.2.trans_lt hh)
    have i := hasDerivAt_id' y
    refine ⟨_, (i.neg.sub ((i.pow 2).div_const 2)).sub
      ((i.const_sub 1).log hp.ne'), ?_⟩
    rw [sub_nonneg,div_le_iff₀ hp]
    norm_num
    nlinarith [sq_nonneg y])
  norm_num at h
  linarith

theorem log_lo {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) :
    -x - x^2/(2*(1-x)) ≤ log (1-x) := by
  have h := advance (u := fun y => log (1-y)+y + y^2/(2*(1-y))) hx (by
    intro y hy
    have hp := sub_pos.mpr (hy.2.trans_lt hh)
    have i := hasDerivAt_id' y
    refine ⟨_, (((i.const_sub 1).log hp.ne').add i).add
      ((i.pow 2).div ((i.const_sub 1).const_mul 2) (by positivity)), ?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg y])
  norm_num at h
  linarith

theorem pairlog {x : ℝ} (hx : x^2 < 1) :
    log (1-x) + log (1+x) = log (1-x^2) := by
  rw [← log_mul (by nlinarith : 1-x ≠ 0) (by nlinarith : 1+x ≠ 0)]
  ring_nf

theorem log_rate {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) (hl : t < 1) :
    -x / (1-t) ≤ log (1-x) := by
  have hp : 0 < 1-x := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have h : -x/(1-x) ≤ log (1-x) := by
    rw [show -x/(1-x) = 1-(1-x)⁻¹ by field_simp; ring]
    linarith
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by linarith) hp]
  nlinarith
