module
public import E.LogRules

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s m j : ℝ}

def bare (D : Data) (n s : ℝ) := 1+D.a*(D.C-D.l*n)+100/√s
def height (D : Data) (n s : ℝ) := D.bare n s + D.a*log (D.ratio n s)
def wall (D : Data) (n s : ℝ) :=
  max (exp (D.height n s)) ((exp (D.height n s)+exp (D.bare n s))/2)

theorem wall_pos (D : Data) (n s : ℝ) : 0 < D.wall n s :=
  (exp_pos _).trans_le (le_max_left _ _)

theorem wall_room (r : Ready D) (hi : n ≤ D.N) (low : D.wall n s < 1) :
    D.Room n := by
  refine ⟨hi,?_⟩
  by_contra! t
  have a : 1 ≤ D.bare n s := by
    unfold bare
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg r.ap.le
      (sub_nonneg.mpr t.le))) (div_nonneg (by norm_num) (sqrt_nonneg _))
  have q := (le_max_right _ _).trans_lt low
  linarith only [q,exp_pos (D.height n s),add_one_le_exp (D.bare n s),a]

theorem wall_growth {b : ℝ} (u : D.height m j - D.height n s ≤ b)
    (v : D.bare m j - D.bare n s ≤ b) :
    D.wall m j ≤ exp b * D.wall n s := by
  have a := exp_ratio u
  have d := exp_ratio v
  unfold wall
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max a (by linarith only [a,d])

theorem bonus (r : Ready D) (n0 : 0 < n) (s0 : 0 < s) (w : 2 < D.root n s) :
    16 < D.ratio n s := by
  have z := pow_lt_pow_left₀ w (by norm_num) (by decide : (4:ℕ) ≠ 0)
  rw [root_pow r n0 s0] at z
  norm_num at z
  exact z

theorem wall_early (r : Ready D) (g : 1 ≤ D.ratio n s) :
    D.wall n s = exp (D.height n s) := by
  have b : D.bare n s ≤ D.height n s :=
    le_add_of_nonneg_right (mul_nonneg r.ap.le (log_nonneg g))
  exact max_eq_left (by linarith only [exp_le_exp.mpr b])

theorem wall_late (r : Ready D) (n0 : 0 < n) (s0 : 0 < s) (w : D.root n s ≤ 2) :
    D.root n s * D.wall n s ≤ 2 * exp (D.height n s) := by
  have p := root_pos r n0 s0
  have g : D.root n s * exp (D.bare n s) ≤ 2 * exp (D.height n s) := by
    by_cases d : 1 ≤ D.ratio n s
    · exact mul_le_mul w (exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg r.ap.le (log_nonneg d)))) (exp_pos _).le (by norm_num)
    have a := log_nonpos (ratio_pos r n0 s0).le (not_le.mp d).le
    have t : log (D.ratio n s) = 4*log (D.root n s) := by
      conv_lhs => rw [← root_pow r n0 s0,Real.log_pow]
      norm_num
    have b : log (D.root n s) ≤ D.a*log (D.ratio n s) := by
      linarith only [t,mul_le_mul_of_nonpos_right r.al a,a]
    apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ)≤2))
    rw [← exp_log p,← exp_add,exp_le_exp,height]
    linarith
  rw [wall,mul_max_of_nonneg _ _ p.le]
  have a := mul_le_mul_of_nonneg_right w (exp_pos (D.height n s)).le
  exact max_le a (by linarith only [a,g])

theorem log_ratio (r : Ready D) (p : 0 < n) (q : 0 < s) :
    log (D.ratio n s) = log D.R+2*log n-(log D.N+log s) := by
  have := r.Np
  have := r.Rp
  rw [ratio,log_div (by positivity) (by positivity),log_mul r.Rp.ne' (by positivity),
    log_mul r.Np.ne' q.ne',Real.log_pow]
  norm_num
