module
public import P.Signal

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {D : Data} {b s n a B m : ℝ}

def provisions (b B : ℝ) := allowance b + (1000+1200*B)

def meter (D : Data) (b B n m : ℝ) :=
  4*provisions b B * max 0 (2/D.C - 1/(D.l*(n+m))) + m*(2/D.C*D.u+D.t)

theorem provisions_nn (bp : 1 ≤ b) (p : 1 ≤ B) : 0 ≤ provisions b B := by
  have : 0 < b := by linarith
  have : 0 < B := by linarith
  unfold provisions allowance; positivity

theorem meter_nn (r : Ready D) (bp : 1 ≤ b) (p : 1 ≤ B) (mp : 0 ≤ m) (n : ℝ) :
    0 ≤ meter D b B n m := by
  have := provisions_nn bp p
  have := r.Cp
  have := r.Np
  unfold meter Data.u Data.t; positivity

theorem meter_mono (r : Ready D) (bp : 1 ≤ b) (p : 1 ≤ B) (mp : 0 ≤ m)
    {y : ℝ} (x : 0 < y) (q : y ≤ n) : meter D b B y m ≤ meter D b B n m := by
  have := provisions_nn bp p
  have := r.lp
  unfold meter;gcongr

theorem meter_step (r : Ready D) (z : Room D n) (bp : 1 ≤ b) (p : 1 ≤ B)
    (mp : 0 ≤ m) (q : m+1 ≤ n) :
    meter D b B n m + allowance b*D.leak n + errors D B n ≤ meter D b B n (m+1) := by
  have l := r.lp
  have c := r.Cp
  have a := z.np r
  have j : D.C ≤ D.l*(n+m) := by linarith only [z.thick,mul_nonneg l.le mp]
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
  have h := mul_le_mul_of_nonneg_left gap (provisions_nn bp p)
  rw [meter,meter,max_eq_right (u _ j),max_eq_right (u _ d)]
  unfold errors
  unfold provisions at h ⊢
  linarith only [h]

theorem meter_max (r : Ready D) (bp : 1 ≤ b) (p : 1 ≤ B) (mp : 0 ≤ m)
    (np : 0 < n) (hi : m ≤ D.N) :
    meter D b B n m ≤ (8*provisions b B + 2*exp (2-D.g))/D.C + 1/D.N := by
  have c := r.Cp
  have l := r.lp
  have a := r.Np
  have y := provisions_nn bp p
  have u : max 0 (2/D.C-1/(D.l*(n+m))) ≤ 2/D.C :=
    max_le (by positivity) (sub_le_self _ (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_left u (show 0 ≤ 4*provisions b B by positivity))
    (mul_le_mul_of_nonneg_right hi (show 0 ≤ 2/D.C*D.u+D.t by unfold Data.u Data.t;positivity))).trans
  unfold Data.u Data.t
  field_simp
  exact le_of_eq (by ring)
