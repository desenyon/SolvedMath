module
public import P.LightRows

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical

def radius (D : Data) := D.C^4
def cutoff (D : Data) := D.C^6
def volume (D : Data) := (D.C/D.l)^2/D.N
def rateCost (D : Data) := D.l/D.C^2

structure Plateau (D : Data) : Prop where
  r : Ready D
  far : cutoff D ≤ D.L
  width : cutoff D*D.N^2*D.l ≤ D.B^2

namespace Plateau
variable {D : Data}

theorem c (z : Plateau D) : 1 ≤ D.C := by linarith [z.r.big]
theorem x (z : Plateau D) : 1000 ≤ radius D := by
  have a : D.C ≤ D.C^4 := by simpa using pow_le_pow_right₀ z.c (by decide : 1 ≤ 4)
  unfold radius;linarith [z.r.big]
theorem xp (z : Plateau D) : 0 < radius D := by linarith [z.x]
theorem xh (z : Plateau D) : radius D ≤ cutoff D :=
  pow_le_pow_right₀ z.c (by decide : 4 ≤ 6)
theorem hp (z : Plateau D) : 0 < cutoff D := z.xp.trans_le z.xh
theorem vol (z : Plateau D) : 0 < volume D :=
  div_pos (sq_pos_of_pos (div_pos z.r.Cp z.r.lp)) z.r.Np
theorem tp (z : Plateau D) : 0 < rateCost D := div_pos z.r.lp (sq_pos_of_pos z.r.Cp)
theorem small (z : Plateau D) : D.l ≤ 1/cutoff D :=
  (le_div_iff₀ z.hp).mpr ((mul_le_mul_of_nonneg_left z.far z.r.lp.le).trans (small_product z.r))
theorem power (z : Plateau D) {n : ℕ} (i : n ≤ 6) : D.C^n ≤ cutoff D :=
  pow_le_pow_right₀ z.c i
theorem lp (z : Plateau D) {n : ℕ} (i : n ≤ 6) : D.l*D.C^n ≤ 1 :=
  (mul_le_mul_of_nonneg_left (z.power i) z.r.lp.le).trans ((le_div_iff₀ z.hp).mp z.small)
theorem smallC (z : Plateau D) : D.l*D.C^3 ≤ 1 := z.lp (by decide)
theorem rate (z : Plateau D) : D.C*D.l^2 ≤ rateCost D := by
  have a := z.r.Cp
  rw [rateCost,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left z.smallC z.r.lp.le]
theorem fog_eq (z : Plateau D) : fog (radius D)*(cutoff D*D.l) = rateCost D := by
  have := z.r.Cp
  unfold rateCost fog radius cutoff;field_simp
theorem fog_le (z : Plateau D) : fog (radius D)*D.l ≤ rateCost D := by
  rw [← z.fog_eq]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left z.r.lp.le (by linarith [z.x,z.xh]))
    (by unfold fog;positivity)
theorem square (z : Plateau D) : D.l/D.C^3 ≤ rateCost D := by
  have := z.r.Cp
  unfold rateCost
  have := z.r.lp
  gcongr
  exact z.c
  norm_num

theorem charge (z : Plateau D) : 3*D.l*D.B ≤ 1/radius D := by
  apply le_trans _ (one_div_le_one_div_of_le z.xp (z.xh.trans z.far))
  rw [le_div_iff₀ z.r.Lp]
  exact z.r.charge
