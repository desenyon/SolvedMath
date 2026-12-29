module
public import P.Asymptotic

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}

def frame (P : Parameters) (x y : ℝ) : Data :=
  ⟨x,y,y*x-log x,P.c,P.a,P.C,P.R,y*x,64*(y*x)^5,x/(100*(y*x)^2),1/(y*x)⟩

structure Flow (X y : ℕ → ℝ) (c : ℝ) : Prop where
  top : Tendsto X atTop atTop
  shift : Tendsto (fun n => y n * X n - log (X n)) atTop (𝓝 c)

namespace Flow
variable (h : Flow X y c)
include h

theorem speed : Tendsto (fun n => y n*X n) atTop atTop := by
  have b := tendsto_log_atTop.comp h.top
  apply tendsto_atTop.2
  intro z
  filter_upwards [b.eventually (eventually_ge_atTop (z+1-c)),
    h.shift.eventually (le_mem_nhds (show c-1<c by linarith))] with n f g
  change z+1-c ≤ log (X n) at f
  linarith

theorem negligible (k : ℕ) :
    Tendsto (fun n => (y n*X n)^k/X n) atTop (𝓝 0) := by
  have b := ((logpow k).comp h.top).const_mul ((2:ℝ)^k)
  rw [mul_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · filter_upwards [h.top.eventually (eventually_ge_atTop 0),
      h.speed.eventually (eventually_ge_atTop 0)] with n f g
    positivity
  filter_upwards [h.top.eventually (eventually_ge_atTop 0),h.speed.eventually
    (eventually_ge_atTop 0),h.shift.eventually_le_const (show c<c+1 by linarith),
    (tendsto_log_atTop.comp h.top).eventually (eventually_ge_atTop (c+1))] with n f g v u
  change c+1 ≤ log (X n) at u
  change _ ≤ 2^k*(log (X n)^k / X n)
  rw [← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ g (by linarith) _) f

theorem beats (k : ℕ) {a b : ℝ} (bp : 0 < b) :
    ∀ᶠ n in atTop, a*(y n*X n)^k ≤ b*X n := by
  have t := (h.negligible k).const_mul a
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const bp,h.top.eventually (eventually_gt_atTop 0)] with n q g
  rwa [← mul_div_assoc,div_le_iff₀ g] at q

theorem ready (P : Parameters) : ∀ᶠ n in atTop, Ready (frame P (X n) (y n)) := by
  have e := (Real.continuous_exp.tendsto _).comp (h.shift.const_mul P.a)
  filter_upwards [h.top.eventually (eventually_ge_atTop 1),h.beats 8 (a:=10^6) zero_lt_one,
    h.speed.eventually (eventually_ge_atTop P.C),
    h.speed.eventually (eventually_ge_atTop (1-c)),
    h.shift.eventually (le_mem_nhds (show c-1<c by linarith)),
    e.eventually_le_const (show exp (P.a*c)<exp (P.a*c)+1 by linarith),
    (h.speed.const_mul_atTop P.ap).eventually (eventually_ge_atTop (exp (P.a*c)+1))]
    with n a b d f g i j
  rw [one_mul] at b
  have q := general_ready P a (L:=y n*X n) (g:=y n*X n-log (X n))
    (by ring) (by linarith) d b (i.trans j)
  simp only [layout,mul_div_cancel_right₀ _ (show X n ≠ 0 by linarith)] at q
  exact q

