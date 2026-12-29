module
public import P.FrontFlow

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem Ok.front_ok (a : d.Ok c ε) (h : Window p c) :
    ∀ᶠ n in atTop, (d.front p n).Ok := by
  have t := h.slow.mul_const (d.S:ℝ)
  rw [zero_mul] at t
  filter_upwards [(h.flow d.U).ready d.A,h.small.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    (thick d h).eventually (eventually_ge_atTop d.A.C),half d h,
    (h.flow d.U).speed.eventually (eventually_ge_atTop (d.S:ℝ)),
    (cap_top d.U).eventually (eventually_ge_atTop (2*d.U)),
    (whereAt d h).eventually (le_mem_nhds (show c-1<c by linarith)),
    (whereAt d h).eventually_le_const (show c<c+1 by linarith),
    t.eventually_le_const zero_lt_one] with n r hi g j k u z b w
  have q : 0 < pace p n := r.lp
  have x : 0 < capN d.U n := r.Np
  let V := d.front p n
  have y : pace p n*V.R = pace p n*n-d.T := by
    change pace p n*((n:ℝ)-d.T/pace p n) = _
    rw [mul_sub,mul_div_cancel₀ _ q.ne']
  refine ⟨r,h.1 n,hi,rfl,?_,g,?_,k.trans r.largeK,a.kp,a.amp,a.basep.le,a.up.le,u,?_,?_⟩
  · exact le_add_of_nonneg_right a.up.le
  · change capN d.U n/2 ≤ (d.front p n).R
    linarith only [j]
  · change exp (1-pace p n*(V.R-d.S)) ≤ d.U/capN d.U n
    rw [← log_le_log_iff (exp_pos _) (div_pos a.up x),log_div a.up.ne' x.ne',log_exp,show log d.U = d.T+5-c by rw [a.u,log_exp]]
    linarith only [y,z,w]
  intro v s f l sp su
  exact a.upper r rfl rfl (j.trans f)
    (by change pace p n*v ≤ log (capN d.U n)+c+1-d.T
        linarith only [mul_le_mul_of_nonneg_left l q.le,y,b]) sp su

theorem Ok.before (a : d.Ok c ε) (h : Window p c) :
    ∀ᶠ n in atTop, (d.front p n).R ≤ (n:ℝ) := by
  filter_upwards [(h.flow d.U).ready d.A] with n r
  exact sub_le_self _ (div_nonneg a.tp r.lp.le)

theorem running (d : Design) (h : Window p c) :
    Tendsto (fun n : ℕ => max 0 ((n:ℝ)-(d.front p n).R+d.S)*
      (annual d.U (amplification d.U)/capN d.U n)) atTop (𝓝 0) := by
  have k := (tendsto_inv_atTop_zero.comp (cap_top d.U)).const_mul (d.S:ℝ)
  have l := (tendsto_const_nhds (x:=(0:ℝ))).max ((distance d h).add k)
  have v := l.mul_const (annual d.U (amplification d.U))
  simp only [mul_zero,_root_.add_zero,max_self,zero_mul] at v
  apply v.congr'
  filter_upwards [(cap_top d.U).eventually (eventually_gt_atTop 0)] with n t
  have e : (n:ℝ)-(d.front p n).R = d.T/pace p n := by
    simp [front]
  rw [e,div_eq_mul_inv (annual _ _),mul_comm (annual _ _),← mul_assoc,
    max_mul_of_nonneg _ _ (inv_nonneg.mpr t.le),zero_mul,add_mul]
  simp only [Function.comp_apply,div_eq_mul_inv]

