module
public import E.Law
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Expo
open Filter Topology
open scoped Classical

variable {F : Type} [Field F] [Fintype F]

theorem root_constant {c : ℝ} (h : 0<c) :
    Tendsto (fun n : ℕ => c ^ (n:ℝ)⁻¹) atTop (𝓝 1) := by
  have a := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (Real.log c)
  have b := (Real.continuous_exp.tendsto _).comp a
  simpa only [one_div,Real.rpow_def_of_pos h,Function.comp_def,mul_zero,Real.exp_zero] using b

theorem root_series {c r : ℝ} (hc : 0<c) (hr : 0<r) :
    Tendsto (fun n : ℕ => (c*r^n) ^ (n:ℝ)⁻¹) atTop (𝓝 r) := by
  have h := (root_constant hc).mul_const r
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.mul_rpow hc.le (by positivity),Real.pow_rpow_inv_natCast hr.le (by omega)]

theorem sharp (odd : (2:F) ≠ 0) (a : ℕ → F) :
    Tendsto (fun n : ℕ => |law n (a n) - 1/size F| ^ (n:ℝ)⁻¹) atTop (𝓝 (1/size F)) := by
  have p := size_pos F
  have h : 0 < 1 / size F := by positivity
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_ge_atTop 2,(root_series h h).eventually_const_lt hl] with n hn g
    exact lt_of_lt_of_le g (Real.rpow_le_rpow (by positivity) (gap_bound (a n) hn).1 (by positivity))
  intro u hu
  obtain ⟨r,g,j⟩ := exists_between hu
  obtain ⟨C,hc,t⟩ := exp_bound odd g
  filter_upwards [eventually_ge_atTop 2,t,(root_series hc (h.trans g)).eventually_lt_const j]
    with n hn v w
  exact lt_of_le_of_lt (Real.rpow_le_rpow (abs_nonneg _) ((gap_bound (a n) hn).2.trans v)
    (by positivity)) w
