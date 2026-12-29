module
public import P.Flow

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}

def capN (U : ℝ) (n : ℕ) := (n:ℝ)+U
def pace (p : ℕ → ℝ) (n : ℕ) := rate (p n)
def endN (U H : ℝ) (n : ℕ) := capN U n/H
def endRate (p : ℕ → ℝ) (U H : ℝ) (n : ℕ) := H*(p n-1/capN U n)

theorem cap_top (U : ℝ) : Tendsto (capN U) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-U))]
    with n t
  unfold capN
  linarith

theorem cap_ratio (U : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)/capN U n) atTop (𝓝 1) := by
  have l := (tendsto_inv_atTop_zero.comp (cap_top U)).const_mul U
  have e := l.const_sub 1
  rw [mul_zero,sub_zero] at e
  apply e.congr'
  filter_upwards [(cap_top U).eventually (eventually_gt_atTop 0)] with n a
  simp only [Function.comp_apply]
  field_simp
  unfold capN
  ring

theorem Window.lin (h : Window p c) (U : ℝ) : Flow (capN U) p c := by
  refine ⟨cap_top U,?_⟩
  have l := (continuousAt_log one_ne_zero).tendsto.comp (cap_ratio U)
  have e := (h.2.2.add (h.small.mul_const U)).add l
  rw [zero_mul,_root_.add_zero,log_one,_root_.add_zero] at e
  apply e.congr'
  filter_upwards [(cap_top U).eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n a b
  simp only [Function.comp_apply,log_div (show (n:ℝ) ≠ 0 by positivity) a.ne']
  unfold capN
  ring

theorem Window.err (h : Window p c) (U : ℝ) :
    Tendsto (fun n => capN U n*(p n)^2) atTop (𝓝 0) := by
  have l := h.square.add ((h.small.pow 2).const_mul U)
  norm_num at l
  apply l.congr'
  filter_upwards with n
  unfold capN
  ring

theorem Window.flow (h : Window p c) (U : ℝ) : Flow (capN U) (pace p) c := by
  refine ⟨cap_top U,?_⟩
  have e := ((h.lin U).shift.sub (h.err U))
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with n
  unfold pace rate
  ring

theorem Window.slow (h : Window p c) : Tendsto (pace p) atTop (𝓝 0) := by
  unfold pace rate
  simpa only [zero_mul] using h.small.mul (h.small.const_sub 1)

theorem Window.endFlow (h : Window p c) (U : ℝ) (q : 0 < H) :
    Flow (endN U H) (endRate p U H) (c-1+log H) := by
  refine ⟨?_,?_⟩
  · unfold endN
    simpa only [div_eq_inv_mul] using (cap_top U).const_mul_atTop (inv_pos.mpr q)
  apply (((h.lin U).shift.sub_const 1).add_const (log H)).congr'
  filter_upwards [(cap_top U).eventually (eventually_gt_atTop 0)] with n a
  rw [endRate,endN,log_div a.ne' q.ne']
  field_simp
  ring

