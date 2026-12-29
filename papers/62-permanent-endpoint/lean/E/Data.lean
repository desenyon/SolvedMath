module
public import E.Crude
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Expo
open Real
open scoped Classical

structure Data where
  N : ℝ
  l : ℝ
  g : ℝ
  c : ℝ
  a : ℝ
  C : ℝ
  R : ℝ
  L : ℝ
  K : ℝ
  B : ℝ
  e : ℝ

namespace Data

def tollScale := exp 500
def u (D : Data) := exp (2-D.g)/D.N
def t (D : Data) := 1/D.N^2
def temp (D : Data) := (1+D.e)*D.l
def safe (D : Data) := 4*D.temp*D.B ≤ D.e/2

structure Ready (D : Data) : Prop where
  cp : 0 < D.c
  cu : D.c ≤ 1/4
  ap : 0 < D.a
  au : 10^6*D.a ≤ D.c
  rp : 10^16 ≤ D.R
  big : 10^6 ≤ D.C
  huge : exp 400 ≤ D.a*D.C
  top : D.C ≤ D.L
  np : 1 ≤ D.N
  lp : 0 < D.l
  eq : D.l*D.N = D.L
  form : D.L = log D.N + D.g
  gt : 1 ≤ D.g
  kp : 1000 ≤ D.K
  largeK : D.L ≤ D.K
  tail : exp (-((1/D.L^2)^2/8)*(D.K/2)) ≤ D.t
  fast : 2*D.l*D.K*D.L^2 ≤ 1
  early : 16*D.L^2*D.K < D.N
  bp : 1 ≤ D.B
  maxsq : D.N^2*D.l ≤ D.B^2
  charge : 3*D.l*D.B*D.L ≤ 1
  ep : 0 < D.e
  eu : D.e ≤ 1
  safe : D.safe
  tiny : exp (D.a*D.g) ≤ D.a*D.L

variable {D : Data}

theorem Ready.Np (r : Ready D) : 0 < D.N := by linarith [r.np]
theorem Ready.Lp (r : Ready D) : 0 < D.L := by linarith [r.big,r.top]
theorem Ready.Cp (r : Ready D) : 0 < D.C := by linarith [r.big]
theorem Ready.Rp (r : Ready D) : 0 < D.R := by linarith [r.rp]
theorem Ready.Bp (r : Ready D) : 0 < D.B := by linarith [r.bp]
theorem Ready.al (r : Ready D) : D.a ≤ 1/1000000 := by linarith [r.au,r.cu]
theorem Ready.tp (r : Ready D) : 0 < D.t := one_div_pos.mpr (sq_pos_of_pos r.Np)

theorem Ready.slow (r : Ready D) : D.l*D.L^2 ≤ 1/1000 := by
  linarith only [r.fast,mul_le_mul_of_nonneg_right r.kp (mul_nonneg r.lp.le (sq_nonneg D.L))]

theorem Ready.small (r : Ready D) : D.l ≤ 1/1000 := by
  have q : 1 ≤ D.L^2 := by nlinarith [r.big,r.top]
  linarith only [r.slow,mul_le_mul_of_nonneg_left q r.lp.le]

structure Room (D : Data) (n : ℝ) : Prop where
  high : n ≤ D.N
  thick : D.C ≤ D.l*n

variable {n : ℝ}

theorem Room.lower (z : Room D n) (r : Ready D) : 10^6 ≤ D.l*n := r.big.trans z.thick
theorem Room.upper (z : Room D n) (r : Ready D) : D.l*n ≤ D.L :=
  (mul_le_mul_of_nonneg_left z.high r.lp.le).trans_eq r.eq
theorem Room.np (z : Room D n) (r : Ready D) : 0 < n :=
  pos_of_mul_pos_right (r.Cp.trans_le z.thick) r.lp.le
theorem Room.floor (z : Room D n) (r : Ready D) : 1000 ≤ n := by
  linarith only [mul_le_mul_of_nonneg_right r.small (z.np r).le,z.lower r]
theorem Room.slow (z : Room D n) (r : Ready D) : D.l*(D.l*n)^2 ≤ 1/1000 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.Cp.trans_le z.thick).le (z.upper r) 2)
    r.lp.le).trans r.slow
