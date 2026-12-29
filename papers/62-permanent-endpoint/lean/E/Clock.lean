module
public import E.Transfer

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s m : ℝ}

def clock (D : Data) (j : ℝ) :=
  tollScale * max 0 (2/D.C - 1/(D.l*j))
def fund (D : Data) (n m : ℝ) := D.clock (n+m) + m*(D.u+D.t)
def main (D : Data) (n m s : ℝ) := D.wall n s + D.fund n m
def bill (D : Data) {I : Type} [Fintype I] (w : I → ℝ) (m s : ℝ) :=
  D.main (size I) m s + D.stock w

theorem clock_pos (D : Data) (j : ℝ) : 0 ≤ D.clock j :=
  mul_nonneg (exp_pos _).le (le_max_left _ _)
theorem fund_pos (r : Ready D) (p : 0 ≤ m) : 0 ≤ D.fund n m :=
  add_nonneg (clock_pos D _) (mul_nonneg p (add_nonneg (div_nonneg
    (exp_pos _).le r.Np.le) r.tp.le))
theorem main_pos (r : Ready D) (p : 0 ≤ m) : 0 ≤ D.main n m s :=
  add_nonneg (wall_pos _ _ _).le (fund_pos r p)
theorem clock_mono (r : Ready D) (p : 0 < n) (h : n ≤ m) : D.clock n ≤ D.clock m := by
  unfold clock tollScale
  have := r.lp
  gcongr

theorem clock_budget :
    11000*exp 200 + 1000 ≤ tollScale/4 := by
  have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100+1) (add_one_le_exp 100) 3
  rw [← exp_nat_mul,show ((3:ℕ):ℝ)*100 = 300 by norm_num] at d
  unfold tollScale
  rw [show (500:ℝ) = 300+200 by norm_num,exp_add]
  linarith only [mul_le_mul_of_nonneg_right d (exp_pos 200).le,add_one_le_exp 200]

theorem clock_step (r : Ready D) (z : Room D n) (p : 0 ≤ m) (q : m+1 ≤ n) :
    D.fund n m + (D.u+D.t) + (11000*exp 200+1000)*D.leak n ≤ D.fund n (m+1) := by
  have l := r.lp
  have c := r.Cp
  have a := z.np r
  have b : D.C ≤ D.l*(n+m) := by linarith only [z.thick,mul_nonneg l.le p]
  have d : D.C ≤ D.l*(n+(m+1)) := by linarith
  have u : ∀ y, D.C ≤ y → 0 ≤ 2/D.C-1/y := by
    intro y hy
    have t := one_div_le_one_div_of_le c hy
    have v := one_div_pos.mpr (c.trans_le hy)
    simp only [div_eq_mul_inv] at t v ⊢
    linarith
  have gap : D.leak n/4 ≤ 1/(D.l*(n+m)) - 1/(D.l*(n+(m+1))) := by
    rw [leak]
    field_simp
    nlinarith only [mul_le_mul (by linarith : n+m ≤ 2*n) (by linarith : n+(m+1) ≤ 2*n)
      (by linarith) (by linarith)]
  rw [fund,fund,clock,clock,max_eq_right (u _ b),max_eq_right (u _ d)]
  linarith only [mul_le_mul_of_nonneg_left gap (show 0 ≤ tollScale from (exp_pos _).le),
    mul_le_mul_of_nonneg_right clock_budget (z.leak_pos r).le]
