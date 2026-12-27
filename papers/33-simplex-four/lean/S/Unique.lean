module
public import S.Representation

@[expose] public section
noncomputable section
namespace Four
open Real Set MeasureTheory Filter Topology

def vanishes (a : ℕ → ℂ) := ∀ u ∈ Ioc (0:ℝ) (1/100), HasSum (fun k => (u:ℂ)^k * a k) 0

theorem zeroth {a : ℕ → ℂ} (h : vanishes a) : a 0 = 0 := by
  let r : ℝ := 1/100
  have hr : 0 < r := by unfold r;norm_num
  let F := fun u : ℝ => ∑' k, (u:ℂ)^k * a k
  have hc : ContinuousOn F (Icc 0 r) := by
    refine continuousOn_tsum (s:=Icc 0 r) (f:=fun k (u : ℝ) => (u:ℂ)^k * a k)
      (fun k => by fun_prop) (h r ⟨hr,le_rfl⟩).summable.norm ?_
    intro k u hu
    simp only [norm_mul,norm_pow,Complex.norm_of_nonneg hu.1,Complex.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 k) (norm_nonneg _)
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
    (hc 0 ⟨le_rfl,hr.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hr)))
  have hh : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with u hu
    exact (h u hu).tsum_eq.symm
  have he : F 0 = a 0 := by
    unfold F
    rw [tsum_eq_single 0 (by intro n hn;simp [zero_pow hn])]
    simp
  exact he.symm.trans (tendsto_nhds_unique ht hh)

theorem tail_zero {a : ℕ → ℂ} (h : vanishes a) : vanishes (fun k => a (k+1)) := by
  intro u hu
  have he := (hasSum_nat_add_iff' 1).mpr (h u hu)
  apply (hasSum_mul_left_iff (show (u:ℂ) ≠ 0 by exact_mod_cast hu.1.ne')).mp
  simpa only [Finset.sum_range_one,zeroth h,mul_zero,sub_zero,pow_succ',mul_assoc] using he

theorem unique_series {a : ℕ → ℂ} (h : vanishes a) (k : ℕ) : a k = 0 := by
  induction k generalizing a with
  | zero => exact zeroth h
  | succ k ih => exact ih (tail_zero h)

def moment (μ : ProbabilityMeasure UnitSeg) (k : ℕ) := ∫ t, (t:ℝ)^k ∂μ.toMeasure

theorem transformed_series (μ : ProbabilityMeasure UnitSeg) (u : U) :
    HasSum (fun k => (u:ℂ)^k * (moment μ k:ℂ)) (transform μ u:ℂ) := by
  let f := fun (k : ℕ) (t : UnitSeg) => ((u:ℂ)*(t:ℂ))^k
  have h (t : UnitSeg) : ‖(u:ℂ)*(t:ℂ)‖ ≤ 1/100 := by
    rw [norm_mul,Complex.norm_of_nonneg u.property.1,Complex.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right u.property.1 t.property.2).trans u.property.2
  have hs : ∀ t, HasSum (fun k => f k t) (K t u:ℂ) := by
    intro t
    rw [K,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,mul_comm]
    exact hasSum_geometric_of_norm_lt_one ((h t).trans_lt (by norm_num))
  have e := hasSum_integral_of_dominated_convergence (μ:=μ.toMeasure)
    (F:=f) (f:=fun t => (K t u:ℂ)) (fun n _ => (1/100:ℝ)^n)
    (fun k => Continuous.aestronglyMeasurable (by unfold f;fun_prop))
    (fun k => Eventually.of_forall fun t =>
      (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h t) k))
    (Eventually.of_forall fun _ => summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (integrable_const _) (Eventually.of_forall hs)
  simp only [f,mul_pow,integral_const_mul,←Complex.ofReal_pow,integral_complex_ofReal] at e
  simpa only [moment,transform,Complex.ofReal_pow] using e

theorem moment_rep : ∃ μ : ProbabilityMeasure UnitSeg, ∀ k : ℕ, vals k = moment μ k := by
  obtain ⟨μ,hμ⟩ := representation
  have hv : vanishes (fun k => (vals k:ℂ) - moment μ k) := by
    intro u hu
    have hh := transformed_series μ ⟨u,hu.1.le,hu.2⟩
    rw [hμ] at hh
    simpa only [sub_self,mul_sub] using (gf_series (u:=u) ⟨hu.1.le,hu.2⟩).sub hh
  exact ⟨μ,fun k => Complex.ofReal_injective (sub_eq_zero.mp (unique_series hv k))⟩
end Four
