module
public import E.Coin

@[expose] public section
noncomputable section
namespace Expo.Data
open Filter Real
open scoped Classical Topology

theorem logpow (n : ℕ) : Tendsto (fun x => log x ^ n / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

theorem term (P : Parameters) : Tendsto (fun x : ℝ => log x + P.g) atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (b-P.g))] with x hx
    linarith

theorem eventually_ready (P : Parameters) : ∀ᶠ x in atTop, Ready (model P x) := by
  have q := ((logpow 8).const_mul ((10:ℝ)^6 * 2^8))
  rw [mul_zero] at q
  filter_upwards [eventually_ge_atTop (1:ℝ), (term P).eventually (eventually_ge_atTop P.C),
    ((term P).const_mul_atTop P.ap).eventually (eventually_ge_atTop (exp (P.a*P.g))),
    tendsto_log_atTop.eventually (eventually_ge_atTop P.g), q.eventually_le_const zero_lt_one]
    with x hx b c d e
  apply sparse_ready P hx rfl b _ c
  have u : (log x + P.g)^8 ≤ (2*log x)^8 :=
    pow_le_pow_left₀ (by linarith [P.gt]) (by linarith) _
  have y : 0 < x := by linarith
  rw [← mul_div_assoc,div_le_iff₀ y] at e
  linarith only [e,u]

theorem eventual_temp (P : Parameters) : ∀ᶠ x in atTop,
    (model P x).temp = (log x+P.g+1)/x := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with x h p
  have a : 0 < log x+P.g := by linarith [P.gt]
  change (1+1/(log x+P.g))*((log x+P.g)/x) = _
  field_simp

theorem limits (P : Parameters) {δ : ℝ} (d : error P.a P.C P.R P.g < δ) :
    ∀ᶠ x : ℝ in atTop, Ready (model P x) ∧ (model P x).temp = (log x+P.g+1)/x ∧
      error P.a P.C P.R P.g+1/x+1/(log x+P.g) < δ := by
  have u : Tendsto (fun x : ℝ => error P.a P.C P.R P.g + 1/x + 1/(log x+P.g)) atTop
      (𝓝 (error P.a P.C P.R P.g)) := by
    simpa only [_root_.add_zero,one_div,Function.comp_apply] using
      ((tendsto_const_nhds (x:=error P.a P.C P.R P.g)).add
        tendsto_inv_atTop_zero).add (tendsto_inv_atTop_zero.comp (term P))
  exact (eventually_ready P).and ((eventual_temp P).and (u.eventually_lt_const d))
