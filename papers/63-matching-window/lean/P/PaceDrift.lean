module
public import P.Slope

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {D : Data} {h b s l x : ℝ}

def pass (D : Data) (s h a b c : ℝ) :=
  (1-birth D.l (radius D) s)*a+birth D.l (radius D) s*b+16/h*(c-b)

theorem birth_bound (a : Pace l x s h) (u : LargeS b s) :
    (1-birth l x s)*(b*l) ≤ birth l x s*gainB b s + b*(fog x*l+2*(l/x)) := by
  obtain ⟨p,q,_,_⟩ := a.bound
  obtain ⟨fp,fu,_,_⟩ := a.offers
  have lp := a.lp
  have xp : 0 < x := by linarith [a.xp]
  have sp := a.sp
  have bp := u.pos
  have eq : birth l x s = fuseFrac l x s*(l*(1-1/x)^2*s) := by
    unfold birth fuseFrac holdRate;field_simp;ring
  have y : b/s ≤ gainB b s := by
    unfold gainB
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right bp.le
      (le_add_of_nonneg_right (by positivity))) sp.le
  have g : 0 ≤ birth l x s := (div_nonneg (by norm_num)
    (by linarith [a.hp] : 0 ≤ h)).trans a.offers.2.2.1
  have e := mul_le_mul_of_nonneg_left y g
  have j : birth l x s*(b/s) = fuseFrac l x s*(b*l)*(1-1/x)^2 := by
    rw [eq];field_simp
  have t : fuseFrac l x s*(1-(1-1/x)^2) ≤ 2/x := by
    apply (mul_le_of_le_one_left (sub_nonneg.mpr a.bound.2.2.2) fu).trans
    simp only [div_eq_mul_inv];nlinarith [sq_nonneg x⁻¹]
  have c := mul_le_mul_of_nonneg_left t (mul_pos bp lp).le
  simp only [div_eq_mul_inv] at c j e ⊢
  linarith only [e,j,c,congrArg (fun r => r*(b*l)) (Pace.equality l x s)]

def plateauFee (b : ℝ) := 20000*b+2*b^2

theorem pass_bound (z : Slope D s h) (u : LargeS b s) :
    (1-birth D.l (radius D) s)*(b*D.l+2*b^2*D.l^2) -
      birth D.l (radius D) s*gainB b s + 16/h*(2*b*(3*D.l+610/s)) ≤
      plateauFee b * rateCost D := by
  have g : 0 ≤ birth D.l (radius D) s := (div_nonneg (by norm_num)
    z.hp'.le).trans z.pace.offers.2.2.1
  have t : D.l^2 ≤ rateCost D :=
    (le_mul_of_one_le_left (sq_nonneg _) z.c).trans z.toPlateau.rate
  have p : D.l/radius D ≤ rateCost D := by
    have q := z.r.Cp
    unfold rateCost radius
    exact div_le_div_of_nonneg_left z.r.lp.le (by positivity) (pow_le_pow_right₀ z.c (by decide))
  have e := birth_bound z.pace u
  have q := mul_le_mul_of_nonneg_left z.recoil u.pos.le
  have f := mul_le_mul_of_nonneg_left z.per u.pos.le
  have i := mul_le_mul_of_nonneg_left p u.pos.le
  unfold plateauFee
  simp only [div_eq_mul_inv] at q f i e ⊢
  linarith only [e,q,f,i,mul_le_mul_of_nonneg_left z.fog_le u.pos.le,
    mul_le_mul_of_nonneg_left t (sq_nonneg b),mul_pos u.pos z.tp,
    mul_nonneg g (mul_nonneg (sq_nonneg b) (sq_nonneg D.l))]

theorem pass_drift {v w y : ℝ} (z : Slope D s h) (u : LargeS b s)
    (small : b*D.l ≤ 1/100) (low : potential b v s ≤ 1)
    (q : log w-log v ≤ D.l) (t : log y-log v ≤ 3*D.l) :
    pass D s h (potential b w s) (potential b v (s+1)) (potential b y (s-2)) ≤
      potential b v s + plateauFee b*rateCost D := by
  have a := z.hp'
  have o : 0 ≤ 16/h := by positivity
  obtain ⟨_,_,l,g⟩ := z.pace.offers
  have j := power_move u.pos small z.r.lp.le le_rfl q s
  have k : 0 ≤ plateauFee b := by have := u.pos;unfold plateauFee;positivity
  have f := (mul_le_mul_of_nonneg_right (pass_bound z u) (potential_pos b v s).le).trans
    (mul_le_of_le_one_right (mul_nonneg k z.tp.le) low)
  unfold pass
  linarith only [f,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr g),
    mul_le_mul_of_nonneg_left (u.power_gain v) (o.trans l),
    mul_le_mul_of_nonneg_left (backward u z.r.lp small t) o]
