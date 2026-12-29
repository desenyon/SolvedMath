module
public import P.Open

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem late_limit (d : Design) (P : Parameters) (h : Window p c) :
    Tendsto (fun n =>
      let S := d.late P p n
      S.η+(S.D.C/S.D.l)*S.stepCost+stageFee S) atTop (𝓝 (d.lateCost P)) := by
  have k := tendsto_inv_atTop_zero.comp (h.flow d.U).speed
  have u := ((tail h d.U).add (tendsto_inv_atTop_zero.comp (cap_top d.U))).mul k
  have b := ((u.const_mul P.C).const_add (d.η/2+(plateauFee d.b+1000)/P.C)).add_const
    (exp (-(P.C-41)/100)*(P.C^6)^4*P.R/d.δ)
  rw [_root_.add_zero,mul_zero,mul_zero,_root_.add_zero] at b
  apply b.congr'
  filter_upwards [(h.flow d.U).plateau P] with n r
  have q : 0 < capN d.U n := r.r.Np
  have y : 0 < pace p n := r.r.lp
  have z : 0 < P.C := r.r.Cp
  have t : 0 < volume (frame P (capN d.U n) (pace p n)) := r.vol
  have eq :
      stageFee (d.late P p n) = exp (-(P.C-41)/100)*(P.C^6)^4*P.R/d.δ := by
    let Z := volume (frame P (capN d.U n) (pace p n))
    change 1/(d.δ*Z)*exp (-(P.C-41)/100)*(P.C^6)^4*(P.R*Z) = _
    have : 0 < Z := t
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp
  dsimp only
  rw [eq]
  simp only [late,Function.comp_apply,frame,Stage.stepCost,rateCost,Data.t,Data.u]
  field_simp
  ring

theorem last_limit (d : Design) (P Q : Parameters) (h : Window p c) :
    Tendsto (fun n => (d.late P p n).cost (d.terminal P Q p n))
      atTop (𝓝 (endCost P Q c)) := by
  have pc : 0 < P.C := by linarith [P.big]
  have r := h.endFlow d.U (show 0 < P.C^6 by positivity)
  have i := (continuous_exp.tendsto _).comp (r.shift.const_sub 2)
  have b := ((i.const_add (tollScale*(2/Q.C))).add
    (tendsto_inv_atTop_zero.comp r.top)).const_add (finalWall P Q)
  have l := (b.add_const (2*10^16*(P.C^6)^3*P.C^5/Q.R)).add
    ((h.flow d.U).rare P ((P.C^6)^5))
  simp only [_root_.add_zero] at l
  apply l.congr'
  filter_upwards with n
  simp only [Stage.cost,late,terminal,frame,lastFund,lastWall,lastThin,cutoff,finalWall,
    one_div,Function.comp_apply]

