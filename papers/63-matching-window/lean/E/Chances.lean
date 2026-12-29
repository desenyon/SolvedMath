module
public import E.Drift

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

theorem mist_range (r : Ready D) (z : Room D n) :
    0 ≤ D.mist n ∧ D.mist n ≤ 1/2 := by
  unfold mist
  have p := r.Cp.trans_le z.thick
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [z.lower r,sq_nonneg (D.l*n-1)]

theorem A_range (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    0 ≤ D.A n s ∧ D.A n s ≤ 1 := by
  obtain ⟨l,u⟩ := mist_range r z
  obtain ⟨a,b⟩ := (z.rate r sp).range
  exact ⟨mul_nonneg (by linarith) a, (mul_le_of_le_one_left a (sub_le_self _ l)).trans b⟩

theorem B_range (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    16/n ≤ D.Bstep n s ∧ D.Bstep n s ≤ 1 := by
  obtain ⟨l,u⟩ := mist_range r z
  have h := z.rate r sp
  obtain ⟨a,b⟩ : 0 ≤ D.stayAt n s ∧ D.stayAt n s ≤ 1 := h.range
  have c := r.cp
  have p := r.lp
  have d : D.c*D.l ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right r.cu p.le,r.small]
  have e : D.c*D.l/2 ≤ 1-D.stayAt n s := by
    rcases le_or_gt s 1000 with hs|hs
    · rw [stayAt,stay,ite_eq_left hs]
      linarith only [mul_le_mul_of_nonneg_left sp (mul_pos c p).le,mul_pos c p]
    rcases le_or_gt (D.stayAt n s) (1/2) with y|y
    · linarith
    rw [odds r z sp hs]
    have t := mul_le_mul (h.speed_min hs) sp (by norm_num) (by linarith [h.speed_min hs])
    have v := mul_le_mul_of_nonneg_left t p.le
    linarith only [mul_le_mul y.le v (by positivity) a,
      mul_le_mul_of_nonneg_right r.cu p.le,p]
  refine ⟨?_,(mul_le_of_le_one_left (sub_nonneg.mpr b) (sub_le_self 1 l)).trans (sub_le_self _ a)⟩
  apply le_trans _ (mul_le_mul (show 1/2 ≤ 1-D.mist n by linarith) e
    (by positivity) (by linarith))
  rw [div_le_iff₀ (z.np r)]
  linarith only [mul_le_mul_of_nonneg_right r.au (r.Cp.trans_le z.thick).le,
    z.tall r,add_one_le_exp 400]

theorem total_prob (D : Data) (n s : ℝ) : D.A n s + D.mist n + D.Bstep n s = 1 := by
  unfold A Bstep
  ring

theorem reserve_nn (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    0 ≤ D.reserve n s := by
  have := (A_range r z sp).1
  have := wall_pos D n s
  have := r.ap
  have := r.lp
  have q : 0 < s := by linarith
  unfold reserve saving
  positivity

theorem reserve_floor (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (low : s ≤ D.l*n) :
    4*D.a*D.l/s*D.wall n s ≤ D.reserve n s := by
  have h := z.rate r sp
  have hi := h.early (low.trans ((z.upper r).trans r.largeK))
  have t := mul_le_mul_of_nonneg_left low r.lp.le
  have d : D.l*s ≤ 1 := by
    linarith only [t,z.slow r,mul_le_mul_of_nonneg_left
      (show D.l*n ≤ (D.l*n)^2 by nlinarith [z.lower r]) r.lp.le]
  have a : 1/4 ≤ D.A n s := by
    have e := mul_le_mul (show 1/2 ≤ 1-D.mist n by linarith [(mist_range r z).2])
      (h.regular hi d) (by norm_num) (by linarith [(mist_range r z).2])
    exact le_trans (by norm_num) e
  unfold reserve
  apply mul_le_mul_of_nonneg_right _ (wall_pos _ _ _).le
  have g : 0 < s := by linarith
  have p := r.lp
  have q := r.ap
  rw [saving,← mul_div_assoc,div_le_div_iff_of_pos_right g]
  linarith only [mul_le_mul_of_nonneg_right a (mul_pos p q).le]
