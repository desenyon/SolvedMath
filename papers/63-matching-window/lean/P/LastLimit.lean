module
public import P.Design

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

def wallTail (A : Parameters) (Y C : ℝ) :=
  exp (101+A.a*(Y-C^6/(2*C)+log (C^30*C^6*C)))

theorem wall_tail (A : Parameters) (Y : ℝ) :
    Tendsto (wallTail A Y) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp (f:=fun C : ℝ => 101+A.a*(Y-C^6/(2*C)+log (C^30*C^6*C)))
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (Y+(101-b)/A.a)] with C l t
  have p : 0 < C := by linarith
  have k : 38*C ≤ C^6/(2*C) := by
    rw [le_div_iff₀ (by positivity)]
    have v : C^3 ≤ C^6 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [v,mul_le_mul_of_nonneg_right l (sq_nonneg C),sq_nonneg C]
  rw [show C^30*C^6*C = C^37 by ring,Real.log_pow]
  push_cast
  have r : (101-b)/A.a ≤ C-Y := by linarith
  rw [div_le_iff₀ A.ap] at r
  linarith only [r,mul_le_mul_of_nonneg_left k A.ap.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) A.ap.le,A.ap]

theorem thin_tail :
    Tendsto (fun C : ℝ => 2*10^16*(C^6)^3*C^5/C^30) atTop (𝓝 0) := by
  have u := (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α:=ℝ) (by decide : 7 ≠ 0))).const_mul (2*10^16)
  rw [mul_zero] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with C h
  simp only [Function.comp_apply]
  field_simp

theorem log_tail (c : ℝ) :
    Tendsto (fun C : ℝ => exp (2-(c-1+log (C^6)))) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp (f:=fun C : ℝ => 2-(c-1+log (C^6)))
  apply tendsto_atBot.2
  intro b
  filter_upwards [(tendsto_log_atTop.comp (tendsto_pow_atTop
    (by decide : 6 ≠ 0))).eventually (eventually_ge_atTop (3-c-b))] with C t
  simp only [Function.comp_apply] at t
  linarith

theorem end_tail (A : Parameters) (Y c : ℝ) :
    Tendsto (fun C : ℝ => wallTail A Y C + (tollScale*(2/Y)+exp (2-(c-1+log (C^6)))) +
      2*10^16*(C^6)^3*C^5/C^30) atTop (𝓝 (tollScale*(2/Y))) := by
  simpa only [_root_.add_zero,_root_.zero_add] using
    ((wall_tail A Y).add ((log_tail c).const_add (tollScale*(2/Y)))).add thin_tail

