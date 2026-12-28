module
public import F.Raise

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set Filter Topology

def radial (b t : ℝ) := b*t*exp (-(b*t^2))

theorem radial_eq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (radial b) (Ioi 0) ∧ ∫ t in Ioi 0, radial b t = 1/2 := by
  let f (t : ℝ) := -exp (-(b*t^2))/2
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt f (radial b t) t := by
    have h := (((((hasDerivAt_id' t).pow 2).const_mul b).neg.exp).neg).div_const 2
    convert h using 1
    simp only [radial,Pi.neg_apply,Pi.pow_apply]
    ring
  have hp (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ radial b t := by
    change 0 < t at ht
    unfold radial; positivity
  have hh : Tendsto f atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (show 2 ≠ 0 by decide)).const_mul_atTop hb)
    unfold f; simpa [Function.comp_def] using h.neg.div_const 2
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hh,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hh]; norm_num [f]⟩

def inc (p : ℕ) (a v t : ℝ) := t⁻¹ * delta p (a*t) v

theorem inc_eq (p : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    IntegrableOn (inc p a v) (Ioi 0) ∧
    (∫ t in Ioi 0, inc p a v t) = g p v * (1/(2*shape p)) := by
  have e : inc p a v = fun t => (g p v / shape p) * radial (a^2/v) t := by
    funext t
    by_cases ht : t = 0
    · simp [ht,inc,radial]
    unfold inc delta damp radial
    rw [mul_pow,div_mul_eq_mul_div]
    field_simp
  rw [e]
  have h := radial_eq (by positivity : 0 < a^2/v)
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]; ring⟩

theorem inc_prod (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (inc p a))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable ?_)).mpr ⟨?_,?_⟩
  · unfold Function.uncurry inc delta damp; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (inc_eq p ha hv).1
  · apply ((g_int p).mul_const (1/(2*shape p))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    refine (inc_eq p ha hv).2.symm.trans ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    change inc p a v t = ‖inc p a v t‖
    have hh := shape_pos p
    have hg := g_nonneg p v
    change 0 < v at hv
    exact (Real.norm_of_nonneg (by unfold inc delta damp; positivity)).symm

theorem step (p : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t⁻¹ * (mass (p+2) (a*t)-mass p (a*t))) (Ioi 0) ∧
    (∫ t in Ioi 0, t⁻¹ * (mass (p+2) (a*t)-mass p (a*t))) = 1/(p+1:ℝ) := by
  have e (t : ℝ) : t⁻¹ * (mass (p+2) (a*t)-mass p (a*t)) = ∫ v in Ioi 0, inc p a v t := by
    unfold inc
    rw [integral_const_mul,mass_step]
  simp_rw [e]
  refine ⟨(inc_prod p ha).integral_prod_right,?_⟩
  rw [← integral_integral_swap (inc_prod p ha)]
  have h : EqOn (fun v => ∫ t in Ioi 0, inc p a v t) (fun v => g p v * (1/(2*shape p))) (Ioi 0) :=
    fun _ hv => (inc_eq p ha hv).2
  rw [setIntegral_congr_fun measurableSet_Ioi h,integral_mul_const,g_total,one_mul,shape,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
