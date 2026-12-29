module
public import P.LastLimit

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem decay (d : Design) (R : ℝ) :
    Tendsto (fun C : ℝ => exp (-(C-41)/100)*(C^6)^4*R/d.δ) atTop (𝓝 0) := by
  have l := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).comp
    ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).const_mul_atTop (by norm_num : (0:ℝ)<1/100))
  have q := l.const_mul (exp (41/100)*100^24*R/d.δ)
  rw [mul_zero] at q
  apply q.congr'
  filter_upwards with C
  simp only [Function.comp_apply]
  rw [show -(C-41)/100 = 41/100+-(1/100*C) by ring,exp_add]
  ring

theorem shrink (b : ℝ) : Tendsto (fun x : ℝ => b/x) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul b

theorem select (a : d.Ok c ε) (t : d.Tame) :
    ∃ P Q : Parameters, P.c = d.A.c ∧ Q.c = d.A.c ∧ d.Valid P Q c := by
  have u := ((shrink (4*10^16)).const_add (exp (-(d.δ*d.b))+d.η)).const_mul
    (amplification d.U)
  rw [_root_.add_zero] at u
  obtain ⟨R,r,j⟩ := ((eventually_ge_atTop (10^16:ℝ)).and (u.eventually_lt_const t)).exists
  have y := (shrink 2).const_mul tollScale
  rw [mul_zero] at y
  obtain ⟨Y,y1,y2⟩ := ((eventually_ge_atTop d.A.C).and
    (y.eventually_lt_const (half_pos a.ep))).exists
  have i := ((((shrink (8*provisions d.b d.B+2*exp (2-c))).const_add
    (exp (-(d.δ*d.b)))).add_const d.η).add_const (4*10^16/R)).const_mul (amplification d.U)
  rw [_root_.add_zero] at i
  have f := ((shrink (plateauFee d.b+1000)).const_add (d.η/2)).add (decay d R)
  rw [_root_.add_zero,_root_.add_zero] at f
  obtain ⟨C,h,b,z,lo,m,o⟩ := ((eventually_ge_atTop d.A.C).and
    ((eventually_ge_atTop R).and ((eventually_ge_atTop (100/d.δ)).and
    ((i.eventually_lt_const j).and
    ((f.eventually_lt_const (show d.η/2 < d.η by linarith [a.ep])).and
    ((end_tail d.A Y c).eventually_lt_const y2)))))).exists
  have r2 : 10^16 ≤ C^30 := (r.trans b).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ C by linarith)
      (by decide : 1 ≤ 30))
  let P := {d.A with R:=R,C:=C,rp:=r,big:=d.A.big.trans h,huge:=d.A.huge.trans (mul_le_mul_of_nonneg_left h d.A.ap.le)}
  let Q := {d.A with R:=C^30,C:=Y,rp:=r2,big:=d.A.big.trans y1,huge:=d.A.huge.trans (mul_le_mul_of_nonneg_left y1 d.A.ap.le)}
  exact ⟨P,Q,rfl,rfl,⟨(div_le_iff₀ a.dp).mp z,b,lo,m,o⟩⟩

