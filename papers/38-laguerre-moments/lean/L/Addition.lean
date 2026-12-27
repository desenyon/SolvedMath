module
public import L.Merge
@[expose] public section
noncomputable section
namespace Lag
open Finset Real Set MeasureTheory Filter

theorem merge_bound (a b x : ℝ) : merge a b x ≤ (|a|+|b|)^2 := by
  have e : ‖ang x‖ = 1 := by simp [ang,Complex.norm_exp]
  have h := norm_add_le ((a:ℂ)*ang x) b
  rw [norm_mul,e,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem mean_bes (a b z : ℝ) :
    mean (fun x => bes (z*merge a b x)) = ∑' n, mean (fun x => bt (z*merge a b x) n) := by
  let μ := volume.restrict (Ioc (0:ℝ) (2*π))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let F := fun (n : ℕ) x => bt (z*merge a b x) n
  have h (n) : Integrable (F n) μ :=
    (show Continuous (F n) by unfold F bt; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let M := |z| * (|a|+|b|)^2
  have hl (n x) : ‖F n x‖ ≤ M^n / fac n := by
    apply bt_dom
    rw [abs_mul,abs_of_nonneg (show 0 ≤ merge a b x from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (merge_bound a b x) (abs_nonneg _)
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _)) ?_
      ((exp_sum M).summable.mul_left (μ.real univ))
    intro n
    simpa using integral_mono (h n).norm (integrable_const (M^n / fac n) (μ:=μ)) (hl n)
  simp only [mean,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity)]
  rw [tsum_div_const,integral_tsum_of_summable_integral_norm h hs]
  rfl

theorem addition (a b z : ℝ) :
    mean (fun x => bes (z*merge a b x)) = bes (z*a^2) * bes (z*b^2) := by
  rw [mean_bes,bes,bes,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (bt_summable _).norm (bt_summable _).norm]
  exact tsum_congr (fun n => bt_merge n a b z)

end Lag
