module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set

def shape (p : ℕ) : ℝ := (p+1:ℝ)/2

theorem shape_pos (p : ℕ) : 0 < shape p := by unfold shape; positivity

def g (p : ℕ) (t : ℝ) := (exp (-t) * (√t)^p / √t) / Gamma (shape p)

@[fun_prop] theorem g_meas (p : ℕ) : Measurable (g p) := by unfold g; fun_prop

theorem g_nonneg (p : ℕ) (t : ℝ) : 0 ≤ g p t := by
  have hg := Gamma_pos_of_pos (shape_pos p)
  unfold g; positivity

theorem g_alt (p : ℕ) (t : ℝ) (ht : 0 < t) :
    g p t = (exp (-t) * t ^ (shape p - 1)) / Gamma (shape p) := by
  rw [g,mul_div_assoc,sqrt_eq_rpow,← rpow_mul_natCast ht.le,← rpow_sub ht]
  congr 3
  unfold shape; ring

theorem g_int (p : ℕ) : IntegrableOn (g p) (Ioi 0) := by
  apply ((GammaIntegral_convergent (shape_pos p)).div_const (Gamma (shape p))).congr
  filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact (g_alt p t ht).symm

theorem g_total (p : ℕ) : ∫ t in Ioi (0:ℝ), g p t = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn (g p)
    (fun t => exp (-t) * t ^ (shape p - 1) / Gamma (shape p)) (Ioi 0) from g_alt p),
    integral_div,← Gamma_eq_integral (shape_pos p),div_self (Gamma_pos_of_pos (shape_pos p)).ne']

theorem g_zero (t : ℝ) : g 0 t = exp (-t) / √t / √π := by
  rw [g,show shape 0 = 1/2 by simp [shape],Gamma_one_half_eq,pow_zero,mul_one]

theorem g_weight {f : ℝ → ℝ} (p : ℕ) (hm : Measurable f)
    (hf : ∀ x, 0 < x → f x ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun x => g p x * f x) (Ioi 0) := by
  refine (g_int p).mono_nonneg ((g_meas p).mul hm).aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (g_nonneg p x) (hf x hx).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_le_of_le_one_right (g_nonneg p x) (hf x hx).2

theorem e_range {x : ℝ} (hx : 0 ≤ x) : exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

theorem icc_mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
