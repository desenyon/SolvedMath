module
public import P.FrontWall

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem distance (d : Design) (h : Window p c) :
    Tendsto (fun n => (d.T/pace p n)/capN d.U n) atTop (𝓝 0) := by
  have b := (tendsto_inv_atTop_zero.comp (h.flow d.U).speed).const_mul d.T
  rw [mul_zero] at b
  apply b.congr'
  filter_upwards with n
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  ring

theorem close (d : Design) (h : Window p c) :
    Tendsto (fun n => (d.front p n).R/capN d.U n) atTop (𝓝 1) := by
  have b := (cap_ratio d.U).sub (distance d h)
  rw [sub_zero] at b
  apply b.congr'
  filter_upwards with n
  rw [← sub_div]
  rfl

theorem whereAt (d : Design) (h : Window p c) :
    Tendsto (fun n => pace p n*n-log (capN d.U n)) atTop (𝓝 c) := by
  have b := (h.flow d.U).shift.sub (h.slow.mul_const d.U)
  rw [zero_mul,sub_zero] at b
  apply b.congr'
  filter_upwards with n
  unfold capN
  ring

theorem thick (d : Design) (h : Window p c) :
    Tendsto (fun n => pace p n*(d.front p n).R) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(whereAt d h).eventually (le_mem_nhds (show c-1<c by linarith)),
    (tendsto_log_atTop.comp (cap_top d.U)).eventually (eventually_ge_atTop (b+d.T+1-c)),
    (h.flow d.U).ready d.A] with n a w r
  have t : 0 < pace p n := r.lp
  change b+d.T+1-c ≤ log (capN d.U n) at w
  change b ≤ pace p n*((n:ℝ)-d.T/pace p n)
  rw [mul_sub,mul_div_cancel₀ _ t.ne']
  linarith

theorem half (d : Design) (h : Window p c) :
    ∀ᶠ n in atTop, capN d.U n/2 ≤ (d.front p n).R-1 := by
  have i := (close d h).sub (tendsto_inv_atTop_zero.comp (cap_top d.U))
  rw [sub_zero] at i
  filter_upwards [i.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    (cap_top d.U).eventually (eventually_gt_atTop 0)] with n q b
  simp only [Function.comp_apply,← one_div (capN d.U n),← sub_div] at q
  rw [le_div_iff₀ b] at q
  linarith

theorem Ok.near (a : d.Ok c ε) (h : Window p c) :
    ∀ᶠ n in atTop, (1-d.δ)*capN d.U n ≤ 2*(d.front p n).R-n := by
  have b := ((close d h).const_mul 2).sub (cap_ratio d.U)
  filter_upwards [b.eventually (le_mem_nhds (show 1-d.δ<2*1-1 by linarith [a.dp])),
    (cap_top d.U).eventually (eventually_gt_atTop 0)] with n t q
  rwa [← mul_div_assoc,← sub_div,le_div_iff₀ q] at t

