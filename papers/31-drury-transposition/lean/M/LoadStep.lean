module
public import M.Load

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real
variable [Start] {n l s : ℕ}

theorem jac_loss (h : Scale n l) (hs : first ≤ s) (sl : s ≤ l) :
    (tri s:ℝ) ≤ n * drop l s := by
  have d := side_nn l s
  have u : side l s ≤ 1/2 := by unfold side; linarith [(drop_bounds (first_one.trans hs) sl).2]
  have v : side l s ^4 ≤ drop l s := by
    have b := pow_le_of_le_one d (show side l s ≤ 1 by linarith) (by decide : (4:ℕ) ≠ 0)
    unfold side at *
    linarith
  have w : (tri s:ℝ) ≤ capAt s := by exact_mod_cast Nat.le_add_right (tri s) first
  exact (w.trans (side_fourth h hs sl)).trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) v
    (by positivity) (by positivity))

theorem load_one (h : Scale n l) (hs : first ≤ s) (sl : s ≤ l) :
    part s * (1-3*drop l s) ≤ (s:ℝ)*height n l s^2 / n := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  have tn : tri s ≤ n := by
    have := tri_le s
    have := h.lo
    have := Nat.pow_le_pow_left sl 2
    omega
  have f := height_sq n l s
  rw [Nat.cast_sub tn,axis] at f
  have sq := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr tn)) (sq_nonneg (drop l s))
  have p : 0 ≤ (tri s:ℝ)*drop l s := by unfold drop; positivity
  have t : (n:ℝ)*(1-3*drop l s) ≤ capAt s * height n l s^2 := by
    linarith only [sq,p,jac_loss h hs sl,f]
  have v : 0 < (capAt s:ℝ) := by exact_mod_cast cap_pos _
  unfold part
  field_simp
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) s)]

theorem part_price (hs : first ≤ s) (hl : first^2 ≤ l) :
    part s * (2*part s + 3*drop l s) ≤ 20*(budget l (idx s)-budget l (idx s+1)) := by
  have h := idx_pos hs
  have a : (1:ℝ) ≤ idx s := by exact_mod_cast h
  have b : 0 < (idx s:ℝ) := by linarith
  have f := (part_bounds hs).2.2
  have g : part s ≤ 4/((idx s:ℝ)+1) := by
    refine f.trans ?_; field_simp; linarith
  have e : √(idx s:ℝ) ≤ idx s := by
    rw [sqrt_le_iff]; exact ⟨b.le,by nlinarith⟩
  have u : part s ≤ 8*drop l (idx s) := by
    have j := one_div_le_one_div_of_le (sqrt_pos.mpr b) e
    unfold drop
    simp only [div_eq_mul_inv] at *
    linarith [show 0 ≤ √(idx s:ℝ) * (√(l:ℝ))⁻¹ by positivity]
  have v : 2*part s + 3*drop l s ≤ 30*drop l (idx s) := by
    linarith [drop_idx hs hl,(part_bounds hs).1]
  have q : 0 ≤ 2*part s + 3*drop l s := by
    have := (part_bounds hs).1; unfold drop; positivity
  have m := mul_le_mul g v q (by positivity)
  have w := loss_step l h
  simp only [div_eq_mul_inv] at m w
  linarith only [m,w]

theorem load_step (h : Scale n l) (hl : first^2 ≤ l) (hs : first ≤ s) (sl : s ≤ l) :
    (log (capAt s) + 20*budget l (idx (s+1))) -
     (log (capAt (s-1)) + 20*budget l (idx s)) ≤ (s:ℝ)*height n l s^2/n := by
  rw [idx_succ hs]
  linarith only [log_gap hs,part_price hs hl,load_one h hs sl]

end Remainder
