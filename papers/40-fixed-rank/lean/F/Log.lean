module
public import F.Step
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set Filter Topology Finset

def diff (a b t : ℝ) := t⁻¹ * (exp (-(a*t)) - exp (-(b*t)))

theorem diff_le {a b t : ℝ} (ht : 0 < t) :
    diff a b t ≤ (b-a)*exp (-(a*t)) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a*t-b*t)) (exp_pos (-(a*t))).le
  rw [← exp_add,show a*t-b*t+ -(a*t) = -(b*t) by ring] at h
  rw [diff,inv_mul_le_iff₀ ht]
  linarith

theorem diff_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (diff a b) (Ioi 0) := by
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t => exp (-(x*t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
  refine (((hi a ha).const_mul b).add ((hi b hb).const_mul a)).mono'
    (Measurable.aestronglyMeasurable (by unfold diff; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he : diff b a t = -diff a b t := by unfold diff; ring
  rw [Real.norm_eq_abs,Pi.add_apply]
  have hl := diff_le (a := b) (b := a) ht
  rw [he] at hl
  have hp (x y : ℝ) (h : 0 < x) := mul_pos h (exp_pos (-(y*t)))
  have hr := diff_le (a := a) (b := b) ht
  apply abs_le.mpr
  constructor <;> linarith [hp a a ha,hp a b ha,hp b a hb,hp b b hb]

theorem diff_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi 0, diff a b t) = log (b/a) := by
  have h := Frullani.integral_Ioi_eq (integrableOn_exp_neg_Ioi 0).locallyIntegrableOn ha hb
    (show Tendsto (fun x => exp (-x)) (𝓝[>] 0) (𝓝 1) by
      simpa using (continuous_neg.rexp.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))) tendsto_exp_neg_atTop_nhds_zero (diff_int ha hb)
  simpa only [diff,smul_eq_mul,sub_zero,mul_one] using h

def shift (l : ℕ) := ∑ j ∈ range l, 1 / (2*(j:ℝ)+1)

theorem mass_log (l : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => t⁻¹ * (mass (2*l) (a*t)-exp (-(2*(b*t))))) (Ioi 0) ∧
    (∫ t in Ioi 0, t⁻¹ * (mass (2*l) (a*t)-exp (-(2*(b*t))))) = log (b/a) + shift l := by
  induction l with
  | zero =>
    have hm (t : ℝ) (ht : 0 < t) : mass 0 (a*t) = exp (-(2*a*t)) := by
      unfold mass damp
      rw [g_laplace (sq_nonneg _),sqrt_sq (by positivity),mul_assoc]
    have he : (fun t : ℝ => t⁻¹ * (mass (2*0) (a*t)-exp (-(2*(b*t))))) =ᵐ[volume.restrict (Ioi 0)]
        diff (2*a) (2*b) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [diff, Nat.mul_zero, hm t ht, mul_assoc]
    refine ⟨(diff_int (by positivity) (by positivity)).congr he.symm,?_⟩
    rw [integral_congr_ae he,diff_eval (by positivity) (by positivity),mul_div_mul_left _ _ (by norm_num)]
    simp [shift]
  | succ l ih =>
    have ht := step (2*l) ha
    have he (t : ℝ) : t⁻¹ * (mass (2*(l+1)) (a*t)-exp (-(2*(b*t)))) =
        t⁻¹ * (mass (2*l) (a*t)-exp (-(2*(b*t)))) +
        t⁻¹ * (mass (2*l+2) (a*t)-mass (2*l) (a*t)) := by
      rw [Nat.mul_succ]; ring
    simp_rw [he]
    refine ⟨ih.1.add ht.1,?_⟩
    rw [integral_add ih.1 ht.1,ih.2,ht.2,shift,shift,sum_range_succ]
    push_cast; ring
