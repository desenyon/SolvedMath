module
public import P.Recurrence

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n s κ : ℝ} {D : Data}

theorem scaled_shift (r : Ready D) (z : Room D n) (sp : 1 ≤ s)
    (kp : 0 ≤ κ) (h : κ*D.wall n s ≤ 1) :
    κ*D.wall (n-1) s ≤ κ*D.wall n s + 2*D.l := by
  have lp := r.lp
  have b : D.a*D.l+2*D.l^2 ≤ 2*D.l := by
    linarith only [mul_le_mul_of_nonneg_right r.al lp.le,
      mul_le_mul_of_nonneg_right r.small lp.le,lp]
  linarith only [mul_le_mul_of_nonneg_left (merge_late r z sp) kp,
    mul_le_mul_of_nonneg_right b (mul_nonneg kp (wall_pos D n s).le),
    mul_le_mul_of_nonneg_left h lp.le]

theorem scaled_drift (r : Ready D) (z : Room D n) (sp : 1 ≤ s)
    (kp : 0 ≤ κ) (h : κ*D.wall n s ≤ 1) :
    (1-D.Bstep n s)*(κ*D.wall (n-1) s)+D.Bstep n s*(κ*D.wall n (s+1)) ≤
      κ*D.wall n s + 5*D.leak n := by
  obtain ⟨f,q⟩ := mist_range r z
  have a : D.mist n * D.l = D.leak n := by rw [mist,leak]; ring
  have d := mul_le_of_le_one_right (z.leak_pos r).le h
  have y := mul_le_mul_of_nonneg_left (drift r z sp)
    (mul_nonneg kp (show 0 ≤ 1-D.mist n by linarith))
  have g := mul_nonneg kp (reserve_nn r z sp)
  unfold reserve A at g
  unfold Bstep
  linarith only [y,mul_le_mul_of_nonneg_left (scaled_shift r z sp kp h) f,a,d,g,
    mul_nonneg f (mul_nonneg (z.leak_pos r).le (mul_nonneg kp (wall_pos D n s).le))]

theorem leak_tiny (r : Ready D) (z : Room D n) (high : D.N/2 ≤ n) :
    D.leak n ≤ 1/D.N := by
  have u := r.Cp.trans_le z.thick
  rw [leak,div_le_div_iff₀ (sq_pos_of_pos u) r.Np]
  linarith only [mul_le_mul_of_nonneg_left high r.lp.le,
    mul_le_mul_of_nonneg_left (z.lower r) u.le,u]

theorem small_product (r : Ready D) : D.l*D.L ≤ 1 := by
  have h : D.L ≤ D.L^2 := by nlinarith [r.top,r.big]
  linarith only [r.slow,mul_le_mul_of_nonneg_left h r.lp.le]

theorem L_sq (r : Ready D) : D.L^2 ≤ D.N := by
  linarith only [mul_le_mul_of_nonneg_right (small_product r) r.Np.le,
    congrArg (fun t => t*D.L) r.eq]
