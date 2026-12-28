module
public import E.Wall

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {n M : ℝ}

def tax (D : Data) := 1/(D.e*D.N)

def base (D : Data) :=
  1/D.e*(1/(D.e^2*D.B)) + D.o*(D.B/D.e+2*D.B) + D.u + 48/(D.e^2*D.N) + 1/D.N

def margin (D : Data) := D.base + 3*D.B*D.tax + 2*D.J/(D.e*D.N*D.l)

def raw (D : Data) (n : ℝ) (k : ℕ) (M : ℝ) :=
  D.wall n k + D.toll k + D.tax*(D.N-M) + D.margin

def factor (D : Data) (m : ℕ) := exp (100*D.tax*m)

def bound (D : Data) (n : ℝ) (m k : ℕ) (M : ℝ) :=
  D.factor m * D.raw n k M

theorem tax_pos (r : Ready D) : 0 < D.tax := one_div_pos.mpr (mul_pos r.ep r.Np)

theorem base_nn (r : Ready D) : 0 ≤ D.base := by
  have := r.ep
  have := r.Np
  have := r.Bp
  have := r.up
  have := r.op
  unfold base
  positivity

theorem base_le (r : Ready D) : D.base ≤ D.margin := by
  have := r.ep
  have := r.Np
  have := r.Bp
  have := r.Jp
  have := r.lp
  have := tax_pos r
  rw [margin]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 3*D.B*D.tax)).trans
    (le_add_of_nonneg_right (by positivity))

theorem raw_ge (r : Ready D) (n : ℝ) (k : ℕ) (u : M ≤ D.N) :
    D.margin ≤ D.raw n k M := le_add_of_nonneg_left (add_nonneg
  (add_nonneg (wall_nn _ _ _) (toll_nn r k)) (mul_nonneg (tax_pos r).le (sub_nonneg.mpr u)))

theorem raw_nn (r : Ready D) (n : ℝ) (k : ℕ) (u : M ≤ D.N) : 0 ≤ D.raw n k M :=
  (base_nn r).trans ((base_le r).trans (raw_ge r n k u))

theorem factor_ge (r : Ready D) (m : ℕ) : 1 ≤ D.factor m :=
  one_le_exp_iff.mpr (by have := tax_pos r; positivity)

theorem bound_nn (r : Ready D) (n : ℝ) (m k : ℕ) (u : M ≤ D.N) :
    0 ≤ D.bound n m k M := mul_nonneg (exp_pos _).le (raw_nn r n k u)

theorem raw_le (r : Ready D) (n : ℝ) (m k : ℕ) (u : M ≤ D.N) :
    D.raw n k M ≤ D.bound n m k M :=
  le_mul_of_one_le_left (raw_nn r n k u) (factor_ge r m)

theorem early (r : Ready D) (m k : ℕ) (u : M ≤ D.N) (s : (k:ℝ) ≤ D.N)
    (h : n ≤ D.e*D.N ∨ M ≤ (1-D.e)*D.N) : 1 ≤ D.bound n m k M := by
  apply le_trans _ (raw_le r n m k u)
  have b := (base_nn r).trans (base_le r)
  have t := toll_nn r k
  have z := mul_nonneg (tax_pos r).le (sub_nonneg.mpr u)
  unfold raw
  rcases h with h|h
  · linarith only [wall_high r s h,b,t,z]
  have y : 1 ≤ D.tax*(D.N-M) := by
    rw [tax,one_div,inv_mul_eq_div,le_div_iff₀ (mul_pos r.ep r.Np)]
    linarith
  linarith only [wall_nn D n k,y,b,t]

theorem raw_triple (r : Ready D) (n : ℝ) (k : ℕ) (u : M ≤ D.N)
    {Y : ℝ} (h : M-Y ≤ 3*D.B) :
    D.raw (n-3) k Y ≤ 2*D.raw n (k+2) M := by
  have b := base_nn r
  have t := mul_nonneg (tax_pos r).le (sub_nonneg.mpr u)
  have w := wall_triple r k n
  have g := toll_triple r k
  have j := mul_le_mul_of_nonneg_left h (tax_pos r).le
  unfold raw margin
  linarith only [j,w,g,t,toll_nn r (k+2),b]

theorem base_charge (r : Ready D) (s : D.e*D.N ≤ n) :
    D.tax*(1/(D.e^2*D.B))+D.o*(D.tax*D.B+2*D.B/D.N)+D.u/D.N+48/n^2+1/D.N^2
    ≤ D.base/D.N := by
  have a := r.ep
  have b := r.Np
  have w : 48/n^2 ≤ 48/(D.e*D.N)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (mul_pos a b).le s 2)
  apply le_trans (add_le_add (add_le_add le_rfl w) le_rfl)
  unfold base tax
  exact le_of_eq (by ring)

theorem factor_step (r : Ready D) (m k : ℕ) (n : ℝ) (u : M ≤ D.N) :
    D.bound n m k M + 100*D.tax*D.bound n m k M ≤ D.bound n (m+1) k M := by
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (100*D.tax))
    (bound_nn r n m k u)
  unfold bound factor at a ⊢
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
  linarith only [a]
