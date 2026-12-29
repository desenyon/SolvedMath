module
public import P.PowerDrift

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {D : Data} {b s n a t y z : ℝ}

def signal (D : Data) (a b n : ℝ) :=
  floorB b + a*n^2/D.N*exp (-(D.l*n))

theorem signal_floor (r : Ready D) (ap : 0 < a) (b n : ℝ) :
    floorB b ≤ signal D a b n := by
  have := r.Np
  unfold signal
  exact le_add_of_nonneg_right (by positivity)

theorem signal_pos (r : Ready D) (ap : 0 < a) (bp : 1 ≤ b) (n : ℝ) :
    0 < signal D a b n :=
  (show 0 < floorB b by
    have : 0 < b := by linarith
    unfold floorB;positivity).trans_le (signal_floor r ap b n)

theorem signal_log (r : Ready D) (ap : 0 < a) (bp : 1 ≤ b) (p : 0 < n) (u : 0 < y)
    (tp : 0 ≤ t) (h : 2*(log y-log n)+D.l*(n-y) ≤ t) :
    log (signal D a b y) - log (signal D a b n) ≤ t := by
  have q := r.Np
  have g : a*y^2/D.N*exp (-(D.l*y)) ≤ exp t*(a*n^2/D.N*exp (-(D.l*n))) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) q.ne',log_div (by positivity) q.ne',
      log_mul ap.ne' (by positivity),log_mul ap.ne' (by positivity),
      log_pow,log_pow,log_exp,log_exp,log_exp]
    push_cast;linarith only [h]
  rw [← log_div (signal_pos r ap bp y).ne' (signal_pos r ap bp n).ne',log_le_iff_le_exp
    (div_pos (signal_pos r ap bp y) (signal_pos r ap bp n)),div_le_iff₀ (signal_pos r ap bp n)]
  rw [signal,signal,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_iff.mpr tp)) g

theorem signal_drift (r : Ready D) (room : Room D n) (ap : 0 < a) (bp : 1 ≤ b)
    (sp : 0 < s) (small : b*D.l ≤ 1/100)
    (y : potential b (signal D a b n) s ≤ 1) :
    move D n s (potential b (signal D a b (n-1)) s)
      (potential b (signal D a b n) (s+1)) (potential b (signal D a b (n-3)) (s-2)) ≤
    potential b (signal D a b n) s + allowance b*D.leak n := by
  have l := room.floor r
  have np := room.np r
  have h : LargeS b s := ⟨bp,(signal_floor r ap b n).trans (under bp (signal_pos r ap bp n) sp y)⟩
  apply power_drift r room h small y
  · apply signal_log r ap bp np (by linarith)
    · rw [sub_nonneg,div_le_iff₀ np];linarith [room.lower r]
    have q := log_tangent (by linarith : 0 < n-1) np
    rw [show n-1-n = -1 by ring] at q
    simp only [div_eq_mul_inv] at q ⊢
    linarith only [q]
  apply signal_log r ap bp np (by linarith) (mul_nonneg (by norm_num) r.lp.le)
  linarith only [log_le_log (by linarith : 0 < n-3) (by linarith : n-3 ≤ n)]
