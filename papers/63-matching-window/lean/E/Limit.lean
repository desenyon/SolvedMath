module
public import E.Coin

@[expose] public section
noncomputable section
namespace Expo.Data
open Filter Real
open scoped Classical Topology

theorem logpow (n : ℕ) : Tendsto (fun x => log x ^ n / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

