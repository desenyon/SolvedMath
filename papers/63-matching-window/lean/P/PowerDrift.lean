module
public import P.PowerRate

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {D : Data} {b s n u v w : ℝ}

theorem paid_step (r : Ready D) (z : Room D n) (h : LargeS b s) :
    16/n*(2*b*(3*D.l+610/s)) ≤ D.A n s*(b*D.l/s)+20000*b*D.leak n := by
  have bp := h.pos
  have p := r.lp
  have q := z.np r
  have t := h.sp
  have sp : 1 ≤ s := by linarith [h.big]
  have a := (mul_le_mul_of_nonneg_left (z.small_l r) (one_div_pos.mpr q).le).trans_eq
    (z.leak_eq r)
  have y : 19520/n*(1/s) ≤ D.A n s*(D.l/s)+19520*D.leak n := by
    rcases le_or_gt s (D.l*n) with low|high
    · have v := reserve_floor r z sp low
      have c : 1/4 ≤ D.A n s := by
        unfold reserve saving at v
        have g := mul_pos (div_pos (mul_pos r.ap p) t) (wall_pos D n s)
        apply le_of_mul_le_mul_right _ g
        simp only [div_eq_mul_inv] at v ⊢
        linarith only [v]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (z.leak_pos r).le)
      field_simp
      linarith only [mul_le_mul_of_nonneg_right c (mul_pos p q).le,z.lower r]
    apply le_add_of_nonneg_of_le (mul_nonneg (A_range r z sp).1 (by positivity))
    have g := (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (r.Cp.trans_le z.thick) high.le) (one_div_pos.mpr q).le).trans_eq (z.leak_eq r)
    simp only [div_eq_mul_inv] at g ⊢
    linarith only [g]
  simp only [div_eq_mul_inv] at y a ⊢
  linarith only [mul_le_mul_of_nonneg_left a bp.le,mul_le_mul_of_nonneg_left y bp.le,
    mul_pos bp (z.leak_pos r)]

def allowance (b : ℝ) := 21001*b+2*b^2

theorem drift_rate (r : Ready D) (z : Room D n) (h : LargeS b s) :
    (1-D.Bstep n s)*(b*(D.l-2/n)+2*b^2*D.l^2) - D.Bstep n s*gainB b s +
      16/n*(2*b*(3*D.l+610/s)) ≤ allowance b*D.leak n := by
  have p := (show 0 ≤ 16/n from div_nonneg (by norm_num) (z.np r).le).trans
    (B_range r z (by linarith [h.big] : 1 ≤ s)).1
  unfold allowance
  linarith only [power_odds r z h,paid_step r z h,
    mul_nonneg p (mul_nonneg (sq_nonneg b) (sq_nonneg D.l)),
    mul_le_mul_of_nonneg_left (z.leak_floor r) (sq_nonneg b)]

theorem power_drift (r : Ready D) (z : Room D n) (h : LargeS b s)
    (small : b*D.l ≤ 1/100) (y : potential b u s ≤ 1)
    (q : log v-log u ≤ D.l-2/n) (t : log w-log u ≤ 3*D.l) :
    move D n s (potential b v s) (potential b u (s+1)) (potential b w (s-2)) ≤
      potential b u s + allowance b*D.leak n := by
  have a := z.np r
  have o : 0 ≤ 16/n := by positivity
  obtain ⟨l,g⟩ := B_range r z (by linarith [h.big] : 1 ≤ s)
  have j := power_move h.pos small (show 0 ≤ D.l-2/n by
    rw [sub_nonneg,div_le_iff₀ a];linarith [z.lower r])
    (sub_le_self _ (by positivity)) q s
  have k : 0 ≤ allowance b := by have := h.pos;unfold allowance;positivity
  have f := (mul_le_mul_of_nonneg_right (drift_rate r z h) (potential_pos b u s).le).trans
    (mul_le_of_le_one_right (mul_nonneg k (z.leak_pos r).le) y)
  unfold move
  linarith only [f,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr g),
    mul_le_mul_of_nonneg_left (h.power_gain u) (o.trans l),
    mul_le_mul_of_nonneg_left (backward h r.lp small t) o]
