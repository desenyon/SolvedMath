module
public import P.PaceDrift

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical

structure Stage where
  D : Data
  p : ℝ
  a : ℝ
  b : ℝ
  ε : ℝ
  γ : ℝ
  W : ℝ
  η : ℝ

namespace Stage
variable {G : Stage} {s h n : ℝ}

structure Ok (G : Stage) : Prop extends Plateau G.D where
  low : 0 ≤ G.p
  high : G.p ≤ 1/2
  decay : G.D.l = rate G.p
  ap : 0 < G.a
  bp : 1 ≤ G.b
  smallb : G.b*G.D.l ≤ 1/100
  ep : 100 ≤ G.D.C*G.ε
  gp : 0 ≤ G.γ
  wp : 0 ≤ G.W
  rare : 8*G.D.C*G.D.l*(cutoff G.D)^4*G.W ≤ 1
  large : G.D.K ≤ G.a*volume G.D*exp (-G.D.C)
  slack : 0 ≤ G.η

def levelAt (G : Stage) (n : ℝ) :=
  floorB G.b + G.a*volume G.D*exp (-(G.D.l*n))
def trend (G : Stage) (n s : ℝ) := potential G.b (G.levelAt n) s
def stepCost (G : Stage) :=
  (plateauFee G.b+1000)*rateCost G.D + G.D.u + G.D.t
def amount (G : Stage) (n m s : ℝ) := G.trend n s + G.η + m*G.stepCost

namespace Ok

theorem fee (r : G.Ok) : 0 ≤ G.stepCost := by
  have := r.r.Np
  have := r.tp
  have : 0 < G.b := by linarith [r.bp]
  unfold stepCost plateauFee Data.u Data.t;positivity

theorem nonneg (r : G.Ok) {m : ℝ} (mp : 0 ≤ m) (n s : ℝ) : 0 ≤ G.amount n m s :=
  add_nonneg (add_nonneg (potential_pos _ _ _).le r.slack) (mul_nonneg mp r.fee)

theorem num (r : G.Ok) (n : ℝ) : 0 < G.levelAt n :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos r.ap r.vol) (exp_pos _))

theorem control (r : G.Ok) (hi : G.D.l*n ≤ G.D.C) (sp : 0 < s) (low : G.trend n s ≤ 1) :
    LargeS G.b s ∧ G.D.K ≤ s ∧ G.a*volume G.D*exp (-(G.D.l*n)) ≤ s := by
  have b := under r.bp (r.num n) sp low
  have a := mul_pos r.ap r.vol
  have v : G.a*volume G.D*exp (-(G.D.l*n)) ≤ s :=
    (le_add_of_nonneg_left (show 0 ≤ floorB G.b from sq_nonneg _)).trans b
  exact ⟨⟨r.bp,(le_add_of_nonneg_right (mul_pos a (exp_pos _)).le).trans b⟩,
    r.large.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hi)) a.le).trans v),v⟩

theorem shift (r : G.Ok) {i : ℝ} (ip : 0 ≤ i) (n : ℝ) :
    log (G.levelAt (n-i))-log (G.levelAt n) ≤ i*G.D.l := by
  rw [← log_div (r.num _).ne' (r.num _).ne',
    log_le_iff_le_exp (div_pos (r.num _) (r.num _)),div_le_iff₀ (r.num _)]
  rw [levelAt,levelAt,mul_add,show -(G.D.l*(n-i)) = i*G.D.l + -(G.D.l*n) by ring,exp_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_iff.mpr (mul_nonneg ip r.r.lp.le))
  exact le_of_eq (by ring)

theorem drift (r : G.Ok) (z : Slope G.D s h) (u : LargeS G.b s)
    (low : G.trend n s ≤ 1) (m : ℝ) :
    pass G.D s h (G.amount (n-1) m s) (G.amount n m (s+1)) (G.amount (n-3) m (s-2)) +
      1000*rateCost G.D + G.D.u + G.D.t ≤ G.amount n (m+1) s := by
  have d := pass_drift z u r.smallb low (by simpa using r.shift zero_le_one n :
    log (G.levelAt (n-1))-log (G.levelAt n) ≤ G.D.l)
    (r.shift (by norm_num : (0:ℝ) ≤ 3) n)
  unfold pass at d
  unfold pass amount trend stepCost
  linarith only [d]
