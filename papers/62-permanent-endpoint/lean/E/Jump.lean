module
public import E.Growth

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

theorem triple_shift (r : Ready D) (z : Room D n) (s4 : 4 ≤ s) :
    D.wall (n-3) (s-2) ≤ exp (3*D.l+610/s)*D.wall n (s+1) := by
  have p := z.np r
  have u : 0 < n-3 := by linarith [z.floor r]
  have q : 0 < s-2 := by linarith
  have t : 0 < s := by linarith
  have y : 0 < s-1 := by linarith
  have a := (root_step (show 1 ≤ s-2 by linarith)).2
  have b := (root_step (show 1 ≤ s-1 by linarith)).2
  rw [show s-2+1 = s-1 by ring] at a
  rw [sub_add_cancel] at b
  have e : 1/√(s-2) - 1/√(s+1) ≤ 6/s := by
    have a1 : 1/(s-2) ≤ 2/s := by field_simp;linarith
    have a2 : 1/(s-1) ≤ 2/s := by field_simp;linarith
    simp only [div_eq_mul_inv] at a1 a2 a b ⊢
    have c := (root_step (show 1 ≤ s by linarith)).2
    simp only [div_eq_mul_inv] at c
    linarith only [a1,a2,a,b,c,inv_pos.mpr t]
  have g : log (s+1)-log (s-2) ≤ 6/s := by
    refine (log_tangent (by linarith) q).trans ?_
    field_simp
    linarith
  have m := log_le_log u (by linarith : n-3 ≤ n)
  have h : D.bare (n-3) (s-2)-D.bare n (s+1) ≤ 3*D.l + 600/s := by
    unfold bare
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e,mul_le_mul_of_nonneg_right r.al r.lp.le,r.lp]
  apply wall_growth
  · rw [height,height,log_ratio r u q,log_ratio r p (by linarith)]
    have c := mul_le_mul_of_nonneg_left g r.ap.le
    have d := mul_le_mul_of_nonneg_right r.al (show 0 ≤ 6/s by positivity)
    simp only [div_eq_mul_inv] at h c d ⊢
    linarith only [h,c,d,mul_le_mul_of_nonneg_left m r.ap.le,inv_pos.mpr t]
  exact h.trans (by gcongr;norm_num)

theorem triple_shift_cost (r : Ready D) (z : Room D n) (s4 : 4 ≤ s) :
    D.wall (n-3) (s-2) - D.wall n (s+1) ≤
      (3*D.l+610/s)*exp 200*D.wall n s := by
  let b := 3*D.l+610/s
  have t : 0 < s := by linarith
  have lp := r.lp
  have bp : 0 ≤ b := by unfold b; positivity
  have h : b ≤ 200 := by
    have x : 610/s ≤ 160 := by rw [div_le_iff₀ t]; linarith
    unfold b
    linarith [r.small]
  have sp : 1 ≤ s := by linarith
  have y := (same_weak r (z.np r) sp).trans (sub_le_self _ (half_pos
    (mul_pos (gain_range r sp).1 (exp_pos _))).le)
  have a := exp_tangent b
  have c := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) bp
  have j := mul_le_mul_of_nonneg_right (show exp b ≤ 1+b*exp 200 by linarith only [a,c])
    (wall_pos D n (s+1)).le
  linarith only [triple_shift r z s4,j,mul_le_mul_of_nonneg_left y
    (mul_nonneg bp (exp_pos 200).le)]
