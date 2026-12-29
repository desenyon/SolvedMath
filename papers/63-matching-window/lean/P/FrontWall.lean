module
public import P.Recipe

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem Ok.up (a : d.Ok c ε) : 0 < d.U := a.u.symm ▸ exp_pos _

theorem Ok.amp (a : d.Ok c ε) : 1 ≤ amplification d.U :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by norm_num)) (by linarith [a.up])

theorem Ok.depth_le (a : d.Ok c ε) : (d.S:ℝ) ≤ d.U := by
  linarith only [a.depth,mul_le_mul_of_nonneg_right a.ds a.up.le,a.up]

theorem first {A : Parameters} {D : Data} {x : ℝ} (r : Ready D)
    (e : D.C = A.C) (f : D.R = A.R) (g : D.a = A.a)
    (xp : 0 < x) (xu : x ≤ D.N) (l : log D.N+c-1 ≤ D.l*x) :
    D.wall x 1 ≤ firstWall A c := by
  have q := r.Np
  have t : 1 ≤ D.R := by linarith [r.rp]
  have p := r.Rp
  have i : D.ratio x 1 ≤ D.R*D.N := by
    rw [ratio,mul_one,div_le_iff₀ q,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xu 2) p.le
  have b := log_le_log (ratio_pos r xp zero_lt_one) i
  rw [log_mul p.ne' q.ne'] at b
  have v : exp (D.height x 1) ≤ firstWall A c := by
    rw [firstWall,← e,← f,← g,exp_le_exp,height,bare,sqrt_one,div_one]
    linarith only [mul_le_mul_of_nonneg_left b r.ap.le,mul_le_mul_of_nonneg_left l r.ap.le]
  have u : exp (D.bare x 1) ≤ firstWall A c := by
    rw [firstWall,← e,← f,← g,exp_le_exp,bare,sqrt_one,div_one]
    linarith only [mul_le_mul_of_nonneg_left l r.ap.le,
      mul_nonneg r.ap.le (log_nonneg t),mul_nonneg r.ap.le (log_nonneg r.np)]
  exact max_le v (by linarith only [v,u])

theorem Ok.upper (a : d.Ok c ε) {D : Data} (r : Ready D)
    (e : D.C = d.A.C) (g : D.a = d.A.a) {x s : ℝ}
    (xp : D.N/2 ≤ x) (l : D.l*x ≤ log D.N+c+1-d.T) (sp : 1 ≤ s)
    (su : s ≤ d.S+1) : 1 ≤ d.κ*D.wall x s := by
  have q := r.Np
  have p : 0 < s := by linarith
  have dp := a.dp
  have b : D.N/s ≤ D.ratio x s := by
    rw [ratio,div_le_div_iff₀ p (mul_pos q p)]
    have b1 := mul_le_mul_of_nonneg_right (show 4 ≤ D.R by linarith [r.rp]) (sq_nonneg x)
    linarith only [mul_le_mul_of_nonneg_right b1 p.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos q).le xp 2) p.le]
  have i := log_le_log (div_pos q p) b
  rw [log_div q.ne' p.ne'] at i
  have v := log_le_log p (su.trans a.depth)
  rw [log_mul (by positivity) a.up.ne',a.u,log_exp] at v
  apply a.stop.trans (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr _).trans
    (le_max_left _ _)) a.kp)
  rw [Data.height,bare,← e,← g]
  linarith only [mul_le_mul_of_nonneg_left l r.ap.le,mul_le_mul_of_nonneg_left i r.ap.le,
    mul_le_mul_of_nonneg_left v r.ap.le,div_nonneg (by norm_num : (0:ℝ) ≤ 100) (sqrt_nonneg s)]

