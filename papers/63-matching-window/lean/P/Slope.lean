module
public import P.Plateau

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {D : Data} {h b s : ℝ}

structure Slope (D : Data) (s h : ℝ) : Prop extends Plateau D where
  high : D.K ≤ s
  wide : 1 ≤ D.C*D.l*h

namespace Slope

theorem xs (z : Slope D s h) : radius D ≤ s :=
  z.xh.trans (z.far.trans (z.r.largeK.trans z.high))

theorem sp (z : Slope D s h) : 0 < s := z.xp.trans_le z.xs

theorem hs (z : Slope D s h) : D.C^2 ≤ h := by
  apply le_of_mul_le_mul_left _ (mul_pos z.r.Cp z.r.lp)
  linarith only [z.smallC,z.wide]

theorem hp' (z : Slope D s h) : 0 < h := (sq_pos_of_pos z.r.Cp).trans_le z.hs

theorem inv (z : Slope D s h) : 1/h ≤ D.C*D.l :=
  (div_le_iff₀ z.hp').mpr z.wide

theorem pace (z : Slope D s h) : Pace D.l (radius D) s h := by
  have y := z.r.big
  have p := z.r.Cp
  refine ⟨z.x,z.r.lp,z.sp,by nlinarith [z.hs],?_⟩
  have k : 256*D.C ≤ s := by
    apply le_trans _ z.xs
    have q : D.C^2 ≤ D.C^4 := pow_le_pow_right₀ z.c (by decide)
    unfold radius
    nlinarith
  apply le_of_mul_le_mul_left _ p
  linarith only [k,mul_le_mul_of_nonneg_left z.wide z.sp.le]

theorem concentration (z : Slope D s h) :
    exp (-((1/radius D)^2/8)*s) ≤ D.t := by
  have p := z.r.Lp
  have x := z.xp
  have g : radius D ≤ D.L^2 := (z.xh.trans z.far).trans (by nlinarith [z.r.top,z.r.big])
  apply le_trans _ z.r.tail
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  apply mul_le_mul _ (by linarith [z.high,z.r.kp] : D.K/2 ≤ s)
    (by linarith [z.r.kp]) (by positivity)
  gcongr

theorem diag (z : Slope D s h) : 1/h^2 ≤ rateCost D := by
  have p := z.r.Cp
  have g := pow_le_pow_left₀ (one_div_pos.mpr z.hp').le z.inv 2
  rw [div_pow,one_pow] at g
  apply g.trans
  rw [rateCost,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (z.lp (by decide : 4 ≤ 6)) z.r.lp.le]

theorem per (z : Slope D s h) : 1/h*D.l ≤ rateCost D :=
  (mul_le_mul_of_nonneg_right z.inv z.r.lp.le).trans
    (by rw [mul_assoc,← sq];exact z.toPlateau.rate)

theorem jump (z : Slope D s h) : 1/h*(1/radius D) ≤ rateCost D := by
  apply (mul_le_mul_of_nonneg_right z.inv (one_div_pos.mpr z.xp).le).trans
  apply le_trans _ z.square
  have := z.r.Cp
  unfold radius
  exact le_of_eq (by field_simp)

theorem recoil (z : Slope D s h) : 1/h*(1/s) ≤ rateCost D :=
  (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le z.xp z.xs)
    (one_div_pos.mpr z.hp').le).trans z.jump
