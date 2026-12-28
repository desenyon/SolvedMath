module
public import E.Slope

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {k : ℕ} {n : ℝ}

theorem small_drift (r : Ready D) (s : (k:ℝ)+1 ≤ D.K) (h : D.mist n ≤ D.o) :
    20*D.l ≤ D.adv n k * (D.J*(D.V k-D.V (k+1))) := by
  have a := log_floor k
  have b := (log_slope k).1
  have d : 1 ≤ 2*((k:ℝ)+1)*logStep k :=
    a.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]) b)
  have j := mul_le_mul_of_nonneg_left d (show 0 ≤ 100*D.l by linarith [r.lp])
  have l := r.lp
  have q := r.cp
  have w := r.Jp
  have x : 1/2 ≤ 1-D.mist n := by linarith [r.ou,r.eu]
  rw [adv,stay,ite_eq_left s,V_exact s]
  linarith only [j,r.lp,
    mul_le_mul_of_nonneg_right r.big (show 0 ≤ D.l*(k+1:ℝ)*logStep k by positivity),
    mul_le_mul_of_nonneg_right x (show 0 ≤ D.J*D.c*D.l*(k+1:ℝ)*logStep k by positivity)]

theorem factors {e : ℝ} (p : 0 < e) (u : e ≤ 1/1000) :
    (1+e)^2 ≤ (1-3*e)*((1-e)*(1+20*e)) := by
  have j := mul_le_mul_of_nonneg_left u p.le
  linarith only [j,p,pow_nonneg p.le 3]

theorem keep_drift (r : Ready D) (s : D.K < (k:ℝ)+1) :
    keep D.l D.e k * (1+D.e) * D.l ≤
    (1-D.e)*(1-keep D.l D.e k)*((1-D.e)*((1+20*D.e)*logStep k)) := by
  let x := D.l*(1-D.e)^2*(k+1:ℝ)
  let y := keep D.l D.e k
  have yp : 0 ≤ y := (exp_pos _).le
  have yu := keep_le r.lp D.e k
  have b : y*x ≤ 1-y := by
    have u := mul_le_mul_of_nonneg_left (add_one_le_exp x) yp
    have a : y * exp x = 1 := by
      rw [show y = exp (-x) by unfold x y keep;rw [neg_mul],← exp_add,neg_add_cancel,exp_zero]
    linarith only [a,u]
  have h := r.ep
  have l := r.lp
  have c := (log_slope k).1
  have f : 0 ≤ 1-D.e := by linarith [r.eu]
  have d : (k:ℝ)+2 ≤ (1+D.e)*(k+1:ℝ) := by
    linarith only [r.far,mul_le_mul_of_nonneg_left s.le h.le]
  have t := mul_le_mul_of_nonneg_right d c
  have t' := (log_floor k).trans t
  have g := factors h r.eu
  have a := mul_le_mul_of_nonneg_right t' (show 0 ≤ y * (1+D.e) * D.l by positivity)
  have j := mul_le_mul_of_nonneg_left g (show 0 ≤ y*D.l*(k+1:ℝ)*logStep k by positivity)
  have z : 1-3*D.e ≤ (1-D.e)*(1-D.e)^2 := by
    linarith only [mul_nonneg (sq_nonneg D.e) (show 0 ≤ 3-D.e by linarith [r.eu])]
  have zz := mul_le_mul_of_nonneg_right z
    (show 0 ≤ y*D.l*(k+1:ℝ)*logStep k*((1-D.e)*(1+20*D.e)) by positivity)
  have w := mul_le_mul_of_nonneg_right b
    (show 0 ≤ (1-D.e)*((1-D.e)*((1+20*D.e)*logStep k)) by positivity)
  unfold x at w
  change y * _ * _ ≤ (1-D.e)*(1-y)*_
  linarith only [a,j,zz,w]

theorem adv_drift (r : Ready D) (k : ℕ) (hn : 0 ≤ n) (h : D.mist n ≤ D.o) :
    (1-D.adv n k)*((1+D.e)*D.l) ≤ D.adv n k*((1-D.e)*D.delta k) := by
  have ep := r.ep
  have lp := r.lp
  have z := adv_nn r hn k
  have t : 0 ≤ 1-D.e := by linarith [r.eu]
  by_cases s : (k:ℝ)+1 ≤ D.K
  · have y : (1+D.e)*D.l ≤ 2*D.l := by nlinarith
    refine le_trans ((mul_le_of_le_one_left (by positivity : 0 ≤ (1+D.e)*D.l)
      (sub_le_self _ z)).trans y) ?_
    have a := small_drift r s h
    have d : D.J*(D.V k-D.V (k+1)) ≤ D.delta k := by
      have o := (log_slope k).1
      exact le_add_of_nonneg_left (by positivity)
    have j := mul_le_mul_of_nonneg_left d z
    linarith only [lp,a,j,mul_le_mul_of_nonneg_left r.half (mul_nonneg z (delta_nn r k))]
  have a := keep_drift r (not_le.mp s)
  have sh : D.stay k = keep D.l D.e k := by rw [stay,ite_eq_right s]
  rw [← sh] at a
  have y := mul_le_mul_of_nonneg_right (show 1-D.e ≤ 1-D.mist n by linarith [r.ou])
    (sub_nonneg.mpr (stay_le r k))
  have v := mul_le_mul_of_nonneg_left (delta_lo r k) (mul_nonneg z t)
  have b : (1+D.e)*D.mist n ≤ (1-D.mist n)*(1-D.e)*D.e := by
    have w := mist_pos D n
    nlinarith [r.ou,r.eu,mul_nonneg w (sq_nonneg D.e)]
  have j := (log_slope k).1
  have d := mul_le_mul_of_nonneg_right y
    (show 0 ≤ (1-D.e)*((1+20*D.e)*logStep k) by positivity)
  have m := mul_le_mul_of_nonneg_right b (mul_nonneg (sub_nonneg.mpr (stay_le r k)) lp.le)
  unfold adv at v ⊢
  linarith only [a,d,m,v]
