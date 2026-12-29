module
public import P.Backward

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {D : Data} {b s n x : ℝ}

theorem tax (x : ℝ) (z : 1000 ≤ x) (v : 1000 < s) :
    1-2/x+1/s ≤ level x s*(1+12/√s)+1000/x^2 := by
  have q : 0 < s := by linarith
  have u := mul_le_mul_of_nonneg_right (Rate.level_range z v).1
    (show 0 ≤ 12/√s by positivity)
  have g : 1/s ≤ 1/√s := one_div_le_one_div_of_le (sqrt_pos.mpr q) (by nlinarith [sq_sqrt q.le])
  rw [mul_add,mul_one]
  unfold level at u ⊢
  simp only [div_eq_mul_inv] at u g ⊢
  linarith only [u,g,inv_pos.mpr (sqrt_pos.mpr q)]

theorem expenditure (r : Ready D) (z : Room D n) (h : LargeS b s) :
    b*(D.l-2/n)+b*D.l/s ≤ D.l*s*speed (D.l*n) s (D.root n s)*gainB b s+
      1000*b*D.leak n := by
  have v : 1000 < s := by linarith [h.big]
  have w := z.rate r (by linarith : 1 ≤ s)
  have d : level (D.l*n) s ≤ speed (D.l*n) s (D.root n s) := by
    rw [speed];split
    · apply (Rate.level_range w.thick v).2.trans
      rw [le_div_iff₀ w.wp];linarith
    exact le_rfl
  have t := tax _ w.thick v
  have sp := h.sp
  have k := t.trans (add_le_add_left (mul_le_mul_of_nonneg_right d
    (show 0 ≤ 1+12/√s by positivity)) _)
  have o := z.np r
  have p := r.lp
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left k (mul_pos h.pos p).le) _)
  · exact le_of_eq (by field_simp)
  exact le_of_eq (by unfold gainB leak;field_simp)

theorem power_odds (r : Ready D) (z : Room D n) (h : LargeS b s) :
    (1-D.Bstep n s)*(b*(D.l-2/n))+D.A n s*(b*D.l/s) ≤
      D.Bstep n s*gainB b s + 1001*b*D.leak n := by
  have sp : 1 ≤ s := by linarith [h.big]
  obtain ⟨a,y⟩ := A_range r z sp
  have q := z.leak_pos r
  have bp := h.pos
  have t := mul_le_mul_of_nonneg_left (expenditure r z h) a
  have e : D.Bstep n s = D.A n s*(D.l*s*speed (D.l*n) s (D.root n s)) := by
    rw [Bstep,A,odds r z sp (by linarith [h.big]),mul_assoc (1-D.mist n)]
  have f : D.mist n*D.l = D.leak n := by unfold mist leak;ring
  have g : D.mist n*(b*(D.l-2/n)) ≤ b*D.leak n := by
    rw [← f]
    linarith only [mul_nonneg (mul_nonneg (mist_range r z).1 bp.le)
      (show 0 ≤ 2/n from div_nonneg zero_le_two (z.np r).le)]
  linarith only [t,g,congrArg (fun x => x*gainB b s) e,
    congrArg (fun x => x*(b*(D.l-2/n))) (total_prob D n s),
    mul_le_of_le_one_left (mul_pos bp q).le y]
