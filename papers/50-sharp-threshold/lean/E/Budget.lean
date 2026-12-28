module
public import E.Buffer

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {n M : ℝ}

theorem core_charge (r : Ready D) (m k : ℕ) (M : ℝ)
    (s : D.e*D.N ≤ n) (h : D.mist n ≤ D.o) :
    (1-D.adv n k)*D.bound (n-1) m k M + D.adv n k*D.bound n m (k+1) M +
      D.fee n k ≤ D.bound n m k M := by
  have p := (mul_pos r.ep r.Np).trans_le s
  have y := mul_le_mul_of_nonneg_left (wall_drift r k p.le h)
    (show 0 ≤ D.factor m from (exp_pos _).le)
  have j := mul_le_mul_of_nonneg_left (toll_drift r k s h)
    (show 0 ≤ D.factor m from (exp_pos _).le)
  have c : 0 ≤ D.fee n k := by rw [fee]; split <;> positivity
  have b := le_mul_of_one_le_left c (factor_ge r m)
  unfold bound raw
  linarith only [y,j,b]

theorem small_charge (r : Ready D) (m k : ℕ) (s : D.e*D.N ≤ n) (u : M ≤ D.N) :
    D.factor m*D.tax*(1/(D.e^2*D.B)) + D.o*(D.factor m*D.tax*D.B+2*D.B/D.N)
      + D.u/D.N + 48/n^2 + 1/D.N^2 ≤ D.tax*D.bound n m k M := by
  have np := r.Np
  have bp := r.Bp
  have op := r.op
  have up := r.up
  have z : 0 ≤ D.o*(2*D.B/D.N)+D.u/D.N+48/n^2+1/D.N^2 := by positivity
  have a := le_mul_of_one_le_left z (factor_ge r m)
  have l := (base_le r).trans (raw_ge r n k u)
  have y := (base_charge r s).trans (div_le_div_of_nonneg_right l np.le)
  have q : D.raw n k M /D.N ≤ D.tax * D.raw n k M := by
    rw [tax,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (raw_nn r n k u) (mul_pos r.ep np)
      (mul_le_of_le_one_left np.le (by linarith [r.eu]))
  have g := mul_le_mul_of_nonneg_left (y.trans q)
    (show 0 ≤ D.factor m from (exp_pos _).le)
  unfold bound
  linarith only [a,g]

theorem budget (r : Ready D) (m k : ℕ) (s : D.e*D.N ≤ n) (h : D.mist n ≤ D.o)
    (u : M ≤ D.N) :
    D.step n k (D.bound (n-1) m k M) (D.bound n m (k+1) M)
      (2*D.bound n m k M) (D.factor m*D.tax) ≤ D.bound n (m+1) k M := by
  apply le_trans _ (factor_step r m k n u)
  have p := bound_nn r n m k u
  have g := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (mul_pos r.ep r.Np) s) p
  have t : 16/n*(2*D.bound n m k M) ≤ 32*D.tax*D.bound n m k M := by
    unfold tax
    simp only [div_eq_mul_inv] at g ⊢
    linarith only [g]
  unfold step
  linarith only [t,small_charge r m k s u,core_charge r m k M s h,
    mul_nonneg (tax_pos r).le p]
