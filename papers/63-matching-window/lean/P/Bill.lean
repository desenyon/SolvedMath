module
public import P.Begin

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem fraction (h : Window p c) (U b : ℝ) :
    Tendsto (fun n => b/((capN U n)^2*pace p n)) atTop (𝓝 0) := by
  have l := (tendsto_inv_atTop_zero.comp (cap_top U)).mul
    (tendsto_inv_atTop_zero.comp (h.flow U).speed)
  have e := l.const_mul b
  rw [mul_zero,mul_zero] at e
  apply e.congr'
  filter_upwards with n
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  ring

theorem Ok.bill_small (a : d.Ok c ε) (h : Window p c) :
    ∀ᶠ n in atTop, bill (d.front p n) < ε := by
  have k := ((cap_ratio d.U).mul (tendsto_inv_atTop_zero.comp (h.flow d.U).speed)).const_mul
    (amplification d.U)
  have l := ((k.const_add (d.κ*firstWall d.A c)).add_const d.base).add (running d h)
  simp only [mul_zero,_root_.add_zero] at l
  filter_upwards [l.eventually_lt_const a.cut,(h.flow d.U).ready d.A,eventually_gt_atTop 0,
    (whereAt d h).eventually (le_mem_nhds (show c-1<c by linarith))] with n t r b v
  have q : (n:ℝ) ≤ capN d.U n := le_add_of_nonneg_right a.up.le
  have i := first (A:=d.A) (c:=c) r rfl rfl rfl (by positivity : 0 < (n:ℝ)) q
    (by change log (capN d.U n)+c-1 ≤ pace p n*n;linarith)
  have f : (n:ℝ)/capN d.U n * (pace p n*capN d.U n)⁻¹ =
      (n:ℝ)/((capN d.U n)^2*pace p n) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [Function.comp_apply,f] at t
  exact lt_of_le_of_lt (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left i a.kp) le_rfl) le_rfl) le_rfl) t

theorem Ok.regime (a : d.Ok c ε) (P : Parameters) (h : Window p c) :
    ∀ᶠ n in atTop, (d.middle P p n).Ok := by
  have t := h.slow.const_mul d.b
  rw [mul_zero] at t
  filter_upwards [(h.flow d.U).ready P,h.small.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    t.eventually_le_const (by norm_num : (0:ℝ)<1/100)] with n r u b
  exact ⟨r,h.1 n,u,rfl,by change 0 < 1+8*d.δ;linarith [a.dp],a.bp,a.scale,b,a.ep.le⟩

theorem tail (h : Window p c) (U : ℝ) :
    Tendsto (fun n => exp (2-(pace p n*capN U n-log (capN U n)))) atTop (𝓝 (exp (2-c))) :=
  (continuous_exp.tendsto _).comp ((h.flow U).shift.const_sub 2)

