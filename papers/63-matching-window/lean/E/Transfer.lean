module
public import E.Chances

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

theorem near_paid (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (sm : s ≤ 3) :
    1/n ≤ D.reserve n s := by
  have g := reserve_floor r z sp (by linarith [z.lower r])
  have p := z.np r
  have q : 0 < s := by linarith
  apply le_trans _ g
  rw [div_mul_eq_mul_div,div_le_div_iff₀ p q]
  linarith only [near_floor r z sp sm,sm]

theorem Room.small_l (z : Room D n) (r : Ready D) : D.l ≤ 1/(D.l*n) := by
  rw [le_div_iff₀ (r.Cp.trans_le z.thick)]
  linarith only [z.slow r,mul_le_mul_of_nonneg_left
    (show D.l*n ≤ (D.l*n)^2 by nlinarith [z.lower r]) r.lp.le]

theorem Room.leak_eq (z : Room D n) (r : Ready D) :
    1/n * (1/(D.l*n)) = D.leak n := by
  have := z.np r
  have := r.lp
  rw [leak]
  field_simp

theorem paid (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (h : D.wall n s ≤ 1) :
    16/n*(610/s)*exp 200*D.wall n s ≤ D.reserve n s + 10000*exp 200*D.leak n := by
  have p := z.np r
  have q : 0 < s := by linarith
  have y := z.leak_pos r
  rcases le_or_gt s (D.l*n) with low|high
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (reserve_floor r z sp low)
    apply mul_le_mul_of_nonneg_right _ (wall_pos _ _ _).le
    have c : 10000*exp 200 ≤ exp 400 := by
      have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100+1) (add_one_le_exp 100) 2
      rw [pow_two (exp _),← exp_add,show (100:ℝ)+100=200 by norm_num] at d
      have e : (10000:ℝ) ≤ exp 200 := by linarith only [d]
      rw [show (400:ℝ) = 200+200 by norm_num,exp_add]
      exact mul_le_mul_of_nonneg_right e (exp_pos _).le
    field_simp
    linarith only [c,z.tall r,exp_pos 200]
  apply le_add_of_nonneg_of_le (reserve_nn r z sp)
  have g := one_div_le_one_div_of_le (r.Cp.trans_le z.thick) high.le
  have u := (mul_le_mul_of_nonneg_left g (one_div_pos.mpr p).le).trans_eq (z.leak_eq r)
  apply le_trans (mul_le_of_le_one_right (by positivity) h)
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [mul_le_mul_of_nonneg_left u (exp_pos 200).le,mul_pos (exp_pos 200) y]

theorem triple_paid (r : Ready D) (z : Room D n) (s4 : 4 ≤ s) (h : D.wall n s ≤ 1) :
    16/n * (D.wall (n-3) (s-2)-D.wall n (s+1)) ≤
      D.reserve n s + 11000*exp 200*D.leak n := by
  have p := z.np r
  have b := (mul_le_mul_of_nonneg_left (z.small_l r) (one_div_pos.mpr p).le).trans_eq (z.leak_eq r)
  have q := mul_le_mul_of_nonneg_left (triple_shift_cost r z s4)
    (show 0 ≤ 16/n by positivity)
  have u := mul_le_of_le_one_right (mul_nonneg
    (mul_nonneg (one_div_pos.mpr p).le r.lp.le) (exp_pos 200).le) h
  have g := paid r z (by linarith) h
  simp only [div_eq_mul_inv] at b q u g ⊢
  linarith only [q,u,g,mul_le_mul_of_nonneg_left b (exp_pos 200).le,
    mul_pos (exp_pos 200) (z.leak_pos r)]
