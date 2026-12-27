module
public import L.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
namespace Lag
open Real Set Filter Topology

def bt (x : ℝ) (n : ℕ) := x^n / fac n^2
def bes (x : ℝ) := ∑' n, bt x n

theorem fac_one (n : ℕ) : 1 ≤ fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem exp_sum (x : ℝ) : HasSum (fun n => x^n/fac n) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem bt_dom {x y : ℝ} (h : |x| ≤ y) (n : ℕ) : ‖bt x n‖ ≤ y^n / fac n := by
  simp only [bt,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (fp _)]
  have hf := fp n
  have hg := (abs_nonneg _).trans h
  have hh : fac n ≤ fac n ^ 2 := by nlinarith [fac_one n]
  gcongr

theorem bt_summable (x : ℝ) : Summable (bt x) :=
  Summable.of_norm_bounded (exp_sum |x|).summable (bt_dom le_rfl)

@[fun_prop] theorem continuous_bes : Continuous bes := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have e : ContinuousOn bes (Ioo (x-1) (x+1)) := by
    apply continuousOn_tsum (f:=fun n x => bt x n) _ (exp_sum (|x|+1)).summable
    · exact fun n y hy => bt_dom (abs_le.mpr ⟨by linarith [hy.1,neg_le_abs x],
        by linarith [hy.2,le_abs_self x]⟩) n
    · intro i
      unfold bt
      fun_prop
  exact e.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

@[simp] theorem bes_zero : bes 0 = 1 := by
  rw [bes,tsum_eq_single 0]
  · simp [bt]
  intro i hi
  simp [bt,zero_pow hi]

theorem bes_bound {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ a*b) :
    ‖bes x‖ ≤ exp a * exp b := by
  refine (norm_tsum_le_tsum_norm (bt_summable x).norm).trans ?_
  apply hasSum_le _ (bt_summable x).norm.hasSum ((exp_sum b).mul_left (exp a))
  intro n
  have hf := fp n
  calc
    ‖bt x n‖ = |x|^n / fac n^2 := by simp [bt]
    _ ≤ (a*b)^n / fac n^2 := by gcongr
    _ = (a^n/fac n) * (b^n/fac n) := by rw [mul_pow,sq,div_mul_div_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp a ha n)
      (div_nonneg (pow_nonneg hb n) hf.le)
end Lag
