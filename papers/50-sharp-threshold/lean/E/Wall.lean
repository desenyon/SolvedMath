module
public import E.Drift

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {n : ℝ}

theorem exp_down {x e : ℝ} (p : 0 ≤ x) (b : x ≤ e) :
    exp (-x) ≤ 1-(1-e)*x := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have z : 0 ≤ 1-(1-e)*x := by nlinarith [sq_nonneg (x-1/2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp x) z)
  linarith only [mul_le_mul_of_nonneg_right b p,mul_nonneg (p.trans b) (sq_nonneg x)]

theorem wall_drift (r : Ready D) (k : ℕ) (hn : 0 ≤ n) (h : D.mist n ≤ D.o) :
    (1-D.adv n k) * D.wall (n-1) k + D.adv n k * D.wall n (k+1) ≤ D.wall n k := by
  have a := r.ap
  have l := r.lp
  have t := r.tiny
  have w : D.l ≤ D.J+4 := by linarith [r.low,r.Jp]
  have b := (mul_le_mul_of_nonneg_left w a.le).trans t
  have z := mul_pos a l
  have c : exp (D.a*D.l) ≤ 1 + D.a*((1+D.e)*D.l) := by
    refine (exp_close (by linarith [r.eu] : D.a*D.l ≤ 1/2)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left b z.le, sq_nonneg (D.a*D.l)]
  have d := exp_down (mul_nonneg a.le (delta_nn r k))
    (show D.a*D.delta k ≤ D.e by
      linarith only [r.ep,t,mul_le_mul_of_nonneg_left (delta_hi r k) a.le])
  have y := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (adv_le r hn k))
  have j := mul_le_mul_of_nonneg_left d (adv_nn r hn k)
  rw [wall,wall,wall,height_down,height_shift,mul_add,one_mul,mul_sub,
    sub_eq_add_neg (D.a * D.height n k),exp_add,exp_add]
  rw [mul_left_comm (1-D.adv n k),mul_left_comm (D.adv n k),← mul_add]
  apply mul_le_of_le_one_right (exp_pos _).le
  linarith only [y,j,mul_le_mul_of_nonneg_left (adv_drift r k hn h) a.le]

def toll (D : Data) (k : ℕ) := D.J * D.V k/(D.e*D.N*D.l)

theorem toll_nn (r : Ready D) (k : ℕ) : 0 ≤ D.toll k :=
  div_nonneg (mul_nonneg r.Jp.le (V_nn D k)) (mul_pos (mul_pos r.ep r.Np) r.lp).le

theorem toll_drift (r : Ready D) (k : ℕ) (hn : D.e*D.N ≤ n) (h : D.mist n ≤ D.o) :
    (1-D.adv n k)*D.toll k + D.adv n k*D.toll (k+1) + D.fee n k ≤ D.toll k := by
  have p := mul_pos r.ep r.Np
  have g := mul_pos p r.lp
  suffices a : D.fee n k ≤ D.adv n k*(D.toll k - D.toll (k+1)) by linarith
  rw [toll,toll,← sub_div,← mul_sub,← mul_div_assoc,fee]
  split
  · rename_i y
    apply le_trans (one_div_le_one_div_of_le p hn)
    rw [div_le_div_iff₀ p g]
    linarith only [mul_le_mul_of_nonneg_left (small_drift r y h) p.le,g]
  exact div_nonneg (mul_nonneg (adv_nn r (p.le.trans hn) k)
    (mul_nonneg r.Jp.le (V_step D k).1)) g.le

theorem wall_triple (r : Ready D) (k : ℕ) (n : ℝ) :
    D.wall (n-3) k ≤ 2*D.wall n (k+2) := by
  have a := r.ap
  have b := mul_le_mul_of_nonneg_left (delta_hi r k) a.le
  have c := mul_le_mul_of_nonneg_left (delta_hi r (k+1)) a.le
  have d := mul_le_mul_of_nonneg_left (show D.l ≤ D.J+4 by linarith [r.low,r.Jp]) a.le
  let x := D.a*(3*D.l+D.delta k+D.delta (k+1))
  have e : x ≤ 1/2 := by unfold x; linarith only [r.tiny,b,c,d,r.eu]
  have z : 0 ≤ x := by have := r.lp;have := delta_nn r k;have := delta_nn r (k+1);unfold x;positivity
  have t : exp x ≤ 2 := (exp_close e).trans (by nlinarith)
  rw [wall,height_down,wall,height_shift,height_shift]
  have eq : D.a*(D.height n k+3*D.l) =
      x + D.a*(D.height n k-D.delta k-D.delta (k+1)) := by unfold x; ring
  rw [eq,exp_add]
  exact mul_le_mul_of_nonneg_right t (exp_pos _).le

theorem toll_triple (r : Ready D) (k : ℕ) :
    D.toll k ≤ D.toll (k+2) + 2*D.J/(D.e*D.N*D.l) := by
  have h : D.V k ≤ D.V (k+2)+2 := by
    linarith only [(V_step D k).2,(V_step D (k+1)).2,(log_slope k).2,(log_slope (k+1)).2]
  rw [toll,toll,← add_div]
  apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos r.ep r.Np) r.lp).le
  linarith only [mul_le_mul_of_nonneg_left h r.Jp.le]
