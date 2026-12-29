module
public import E.Height

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

theorem Room.tall (z : Room D n) (r : Ready D) : exp 400 ≤ D.a*(D.l*n) :=
  r.huge.trans (mul_le_mul_of_nonneg_left z.thick r.ap.le)

theorem near_floor (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (sm : s ≤ 3) :
    1 ≤ D.a*(D.l*n)*D.wall n s := by
  have p := z.np r
  have q : 0 < s := by linarith
  have d : 1+2*D.a ≤ D.a*(D.l*n) := by
    linarith only [z.tall r,r.al,add_one_le_exp 400]
  have f : 0 ≤ log D.N-log n := sub_nonneg.mpr (log_le_log p z.high)
  have m : (log D.N-log n)*n ≤ D.N-n := by
    rw [← le_div_iff₀ p]
    exact log_tangent r.Np p
  have b := mul_le_mul_of_nonneg_right m (mul_pos r.ap r.lp).le
  have v := mul_le_mul_of_nonneg_right d f
  have u := log_le_log q (sm.trans (by linarith [r.rp] : (3:ℝ) ≤ D.R))
  have y : log D.N - log n - D.a*D.g ≤ D.height n s := by
    rw [height,log_ratio r p q,bare]
    have a := r.ap
    linarith only [b,v,mul_le_mul_of_nonneg_left u a.le,congrArg (D.a * ·) r.eq,
      congrArg (D.a * ·) r.form,mul_pos a r.Cp,show (0:ℝ) ≤ 100/√s by positivity]
  have t : D.N ≤ n * exp (D.a*D.g) * D.wall n s := by
    have g : exp (log D.N - log n - D.a*D.g) ≤ D.wall n s := (exp_le_exp.mpr y).trans (le_max_left _ _)
    rw [exp_sub,exp_sub,exp_log r.Np,exp_log p,div_le_iff₀ (exp_pos _),
      div_le_iff₀ p] at g
    linarith only [g]
  apply le_of_mul_le_mul_left _ r.Np
  linarith only [t,mul_le_mul_of_nonneg_right r.tiny (mul_pos p (wall_pos D n s)).le,
    congrArg (fun x => x*D.a*n*D.wall n s) r.eq]

theorem merge_shift (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    D.height (n-1) s - D.height n s ≤ D.a*(D.l-2/n) := by
  have p := z.np r
  have q : 0 < s := by linarith
  have t : 0 < n-1 := by linarith [z.floor r]
  rw [height,height,log_ratio r t q,log_ratio r p q,bare,bare]
  have x := log_tangent t p
  rw [show n-1-n = -1 by ring,neg_div] at x
  simp only [div_eq_mul_inv] at x ⊢
  linarith only [mul_le_mul_of_nonneg_left x r.ap.le]

theorem merge_early (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (w : 2 < D.root n s) :
    D.wall (n-1) s ≤ (1+D.a*(D.l-2/n)+2*D.l^2)*D.wall n s := by
  have p := z.np r
  have q : 0 < s := by linarith
  have a := bonus r p q w
  have g : 1 ≤ D.ratio (n-1) s := by
    have np := mul_pos r.Np q
    rw [ratio,lt_div_iff₀ np] at a
    rw [ratio,le_div_iff₀ np]
    have f : n^2 ≤ 16*(n-1)^2 := by nlinarith [z.floor r]
    linarith only [a,mul_le_mul_of_nonneg_left f r.Rp.le]
  rw [wall_early r g,wall_early r (by linarith only [a] : 1 ≤ D.ratio n s)]
  have lo : 0 ≤ D.a*(D.l-2/n) := by
    apply mul_nonneg r.ap.le
    rw [sub_nonneg,div_le_iff₀ p]
    linarith [z.lower r]
  have hi : D.a*(D.l-2/n) ≤ D.l := by
    linarith only [mul_le_mul_of_nonneg_left (show 0 ≤ 2/n by positivity) r.ap.le,
      mul_le_mul_of_nonneg_right r.al r.lp.le,r.lp]
  apply le_trans (exp_ratio (merge_shift r z sp))
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply le_trans (exp_short lo (by linarith [r.small]))
  linarith only [pow_le_pow_left₀ lo hi 2]

theorem merge_late (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    D.wall (n-1) s ≤ (1+D.a*D.l+2*D.l^2)*D.wall n s := by
  have p := z.np r
  have ap := r.ap
  have lp := r.lp
  have g : D.height (n-1) s - D.height n s ≤ D.a*D.l := by
    linarith only [merge_shift r z sp,mul_pos ap (show 0 < 2/n by positivity)]
  apply le_trans (wall_growth g (by unfold bare;linarith))
  apply mul_le_mul_of_nonneg_right _ (wall_pos _ _ _).le
  have u : D.a*D.l ≤ D.l := mul_le_of_le_one_left lp.le (by linarith [r.al])
  apply le_trans (exp_short (mul_pos ap lp).le (by linarith [r.small]))
  linarith only [pow_le_pow_left₀ (mul_pos ap lp).le u 2]
