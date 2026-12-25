import Many.Cost
import Many.Lower
import Many.Star

/-! Growth of star-avoiding edge colorings as the palette grows. -/
noncomputable section
namespace Many
open Filter Real Topology
open scoped Nat

/-- The growth constant for the q labeled colors and cap k. -/
def rate (k q : ℕ) := Palette.B (Fin q) k

/-- The first two terms on the logarithmic scale. -/
def leading (k q : ℕ) :=
  (k:ℝ)*q/2 * log q + q*((k:ℝ)*log k - k - log (k !:ℝ))

def allowance (k : ℕ) := constant k + 6 + |log (√π)| + log k

theorem sandwich {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ q : ℕ in atTop,
      log (Cube.center q k) + √(q:ℝ) - Cube.logLoss q ≤ log (rate k q) ∧
      log (rate k q) ≤ log (Cube.center q k) + √(q:ℝ) + constant k * L q ^2 := by
  filter_upwards [eventually_ge_atTop 4,schedule k,
    smallTilt.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with q hq t u
  have : NeZero q := ⟨by omega⟩
  change tilt q * L q ≤ 1 at u
  unfold rate
  constructor
  · simpa using Cube.many_lower (Fin q) (k:=k) (by simpa) hk
  · simpa using upper (Fin q) hk (by simpa using u) (by simpa using t)

lemma compare {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    leading k q ≤ log (Cube.center q k) ∧
    log (Cube.center q k) ≤ leading k q + L q + log k := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have a := (sums (Nat.mul_pos hk hq)).2
  unfold L at a
  rw [Nat.cast_mul,log_mul kp.ne' qp.ne'] at a
  unfold leading L Cube.center
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_sqrt qp.le,Nat.cast_mul]
  constructor <;> linarith

lemma constant_pos (k : ℕ) : 0 ≤ constant k := by
  unfold constant extra tailCost
  have := Cpos k
  positivity

theorem asymptotic {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ q : ℕ in atTop, |log (rate k q) - leading k q - √(q:ℝ)| ≤ allowance k * L q ^ 2 := by
  filter_upwards [eventually_ge_atTop 1,sandwich hk] with q hq t
  obtain ⟨a,b⟩ := compare hk hq
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have l : L q ≤ L q ^ 2 := by nlinarith [Lge hq]
  have g : 1 ≤ L q ^ 2 := (Lge hq).trans l
  have m : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast hk)
  have p := abs_nonneg (log (√π))
  have d := mul_le_mul_of_nonneg_left g (show 0 ≤ 5 + |log (√π)| + log k by positivity)
  have y := mul_nonneg (constant_pos k) (sq_nonneg (L q))
  have e : Cube.logLoss q ≤ 5 + |log (√π)| + L q := by
    rw [Cube.logLoss,log_mul (by norm_num) qp.ne',L]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),le_abs_self (log (√π)),
      log_nonneg (by exact_mod_cast hq : 1 ≤ (q:ℝ))]
  unfold allowance
  exact abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩

theorem limit {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ => (log (rate k q) - leading k q) / √(q:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun q : ℕ => allowance k * (L q ^2 / √(q:ℝ))) atTop (𝓝 0) := by
    simpa using decay.const_mul (allowance k)
  have lo := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using lo.sub h) (by simpa using lo.add h) ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0,asymptotic hk] with q hq b
    have z : 0 < √(q:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right b z.le
    have id (x : ℝ) : |x| / √(q:ℝ) = |x / √(q:ℝ)| := by rw [abs_div,abs_of_pos z]
    rw [id,sub_div _ (√(q:ℝ)),div_self z.ne',mul_div_assoc] at t
    linarith [abs_le.mp t]
end Many
