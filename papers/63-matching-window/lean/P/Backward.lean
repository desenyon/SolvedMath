module
public import P.Power

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {b s u v l j : ℝ}

theorem power_move (bp : 0 < b) (small : b*l ≤ 1/100) (jp : 0 ≤ j) (hi : j ≤ l)
    (h : log v - log u ≤ j) (s : ℝ) :
    potential b v s ≤ (1+b*j+2*b^2*l^2)*potential b u s := by
  have y := mul_le_mul_of_nonneg_left hi bp.le
  have q := mul_nonneg bp.le jp
  have t := exp_short q (by linarith)
  have e : heightB b v s-heightB b u s ≤ b*j := by
    unfold heightB
    linarith only [mul_le_mul_of_nonneg_left h bp.le]
  apply (exp_ratio e).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [t,pow_le_pow_left₀ q y 2])
    (exp_pos _).le

theorem backward (h : LargeS b s) (lp : 0 < l) (small : b*l ≤ 1/100)
    (rise : log v-log u ≤ 3*l) :
    potential b v (s-2) - potential b u (s+1) ≤
      2*b*(3*l+610/s)*potential b u s := by
  have s4 : 4 ≤ s := by linarith [h.big]
  have q : 0 < s-2 := by linarith
  have t : 0 < s := by linarith
  have y : 0 < s-1 := by linarith
  have a := (root_step (show 1 ≤ s-2 by linarith)).2
  have b1 := (root_step (show 1 ≤ s-1 by linarith)).2
  rw [show s-2+1 = s-1 by ring] at a
  rw [sub_add_cancel] at b1
  have e : 1/√(s-2) - 1/√(s+1) ≤ 6/s := by
    have a1 : 1/(s-2) ≤ 2/s := by field_simp;linarith
    have a2 : 1/(s-1) ≤ 2/s := by field_simp;linarith
    simp only [div_eq_mul_inv] at a1 a2 a b1 ⊢
    have c := (root_step (show 1 ≤ s by linarith)).2
    simp only [div_eq_mul_inv] at c
    linarith only [a1,a2,a,b1,c,inv_pos.mpr t]
  have g : log (s+1)-log (s-2) ≤ 6/s := by
    refine (log_tangent (by linarith) q).trans ?_
    field_simp
    linarith
  have u1 : heightB b v (s-2)-heightB b u (s+1) ≤ b*(3*l+610/s) := by
    unfold heightB
    have r : log v - log (s-2)+100/√(s-2) - (log u - log (s+1)+100/√(s+1)) ≤
        3*l+610/s := by
      simp only [div_eq_mul_inv] at e g ⊢
      linarith only [e,g,rise,inv_pos.mpr t]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left r h.pos.le
  have l1 := h.pos
  have bp : 0 ≤ b*(3*l+610/s) := by positivity
  have j : b*(610/s) ≤ 1/10 := by
    field_simp;linarith [h.tall,h.bp]
  have q1 : b*(3*l+610/s) ≤ 1/2 := by linarith only [j,small]
  have c := exp_short bp q1
  have a1 : exp (b*(3*l+610/s)) ≤ 1+2*b*(3*l+610/s) := by
    linarith only [c,mul_le_mul_of_nonneg_left q1 bp]
  have d : potential b u (s+1) ≤ potential b u s :=
    (h.power_gain u).trans (mul_le_of_le_one_left (potential_pos _ _ _).le
      (sub_le_self _ h.gain.1.le))
  have r := (exp_ratio u1).trans
    (mul_le_mul_of_nonneg_right a1 (potential_pos b u (s+1)).le)
  unfold potential at d ⊢
  linarith only [r,mul_le_mul_of_nonneg_left d bp]
