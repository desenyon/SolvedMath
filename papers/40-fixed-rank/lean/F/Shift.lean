module
public import F.Root

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set

theorem offset (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ x in Ioi 0, if a < x then f x else 0) = ∫ x in Ioi 0, f (a+x) := by
  have he : (fun x => if a < x then f x else 0) = (Ioi a).indicator f := by
    funext x; simp [indicator]
  rw [he,setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi ha)]
  have h := (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) f (Ioi a)
  rw [show (fun x => a+x) ⁻¹' Ioi a = Ioi 0 by ext x; simp] at h
  exact h.symm

theorem g_succ (k : ℕ) {t : ℝ} (ht : 0 < t) :
    g (k+1) t = exp (-t) * (√t)^k / Gamma (shape (k+1)) := by
  rw [g,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ (sqrt_pos.mpr ht).ne']

def shifted (k : ℕ) (s D v u : ℝ) :=
  if s < v*u then g 0 u * exp (-v) * (√(v-s/u))^k / Gamma (shape (k+1)) * exp (-(D/u))
  else 0

theorem shifted_range (k : ℕ) {s D v u : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hv : 0 < v) (hu : 0 < u) : shifted k s D v u ∈ Icc 0 (g (k+1) v * g 0 u) := by
  have hg := Gamma_pos_of_pos (shape_pos (k+1))
  unfold shifted
  split
  · have hx := g_nonneg 0 u
    refine ⟨by positivity, (mul_le_of_le_one_right (by positivity) (e_range
      (div_nonneg hD hu.le)).2).trans ?_⟩
    rw [g_succ k hv,div_mul_eq_mul_div,mul_comm _ (g 0 u),← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt
        (sub_le_self _ (div_nonneg hs hu.le))) _) (by positivity)) hg.le
  · exact ⟨le_rfl,mul_nonneg (g_nonneg _ _) (g_nonneg _ _)⟩

theorem shifted_int (k : ℕ) {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) :
    Integrable (Function.uncurry (shifted k s D))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hi := Integrable.mul_prod (g_int (k+1)) (g_int 0)
  refine hi.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold Function.uncurry shifted
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) <;> fun_prop
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx
  have he := shifted_range k hs hD hx.1 hx.2
  rw [Real.norm_eq_abs,Function.uncurry,abs_of_nonneg he.1]
  exact he.2

theorem shifted_inner (k : ℕ) {s D u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    (∫ v in Ioi 0, shifted k s D v u) = g 0 u * exp (-((s+D)/u)) := by
  have he : (fun v => shifted k s D v u) =
      (fun v => if s/u < v then g 0 u * exp (-v) * (√(v-s/u))^k /
        Gamma (shape (k+1)) * exp (-(D/u)) else 0) := by
    funext v; simp [shifted,div_lt_iff₀ hu]
  rw [he,offset _ (div_nonneg hs hu.le)]
  have h : g 0 u * exp (-((s+D)/u)) = ∫ t in Ioi 0, g 0 u * exp (-((s+D)/u)) * g (k+1) t := by
    rw [integral_const_mul,g_total,mul_one]
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [add_sub_cancel_left,g_succ k ht, add_div,neg_add,exp_add,neg_add,exp_add]
  ring

theorem shifted_point (k : ℕ) {s D v w : ℝ} (hs : 0 ≤ s) (hv : 0 < v) (hw : 0 < w) :
    shifted k s D v (s/v+w) = g (k+1) v * (exp (-(s/v)) *
      (g 0 w * ((√w / √(w+s/v))^(k+1) * exp (-(D/(w+s/v)))))) := by
  let u := s/v+w
  have hu : 0 < u := by unfold u; positivity
  have he : v*u = s+v*w := by unfold u; field_simp
  have ht : s < v*u := by rw [he]; exact lt_add_of_pos_right _ (by positivity)
  have hvu : v-s/u = v*w/u := by field_simp; linarith
  unfold shifted
  rw [ite_eq_left ht, hvu, sqrt_div (by positivity), sqrt_mul hv.le, g_succ k hv,g_zero,g_zero,
    add_comm w (s/v),pow_succ,mul_div_assoc (√v), mul_pow (√v)]
  rw [neg_add,exp_add]
  unfold u
  field_simp

theorem shifted_outer (k : ℕ) {s D v : ℝ} (hs : 0 ≤ s) (hv : 0 < v) :
    (∫ u in Ioi 0, shifted k s D v u) = g (k+1) v * (exp (-(s/v)) *
      ∫ w in Ioi 0, g 0 w * ((√w / √(w+s/v))^(k+1) * exp (-(D/(w+s/v))))) := by
  have h : (fun u => shifted k s D v u) = (fun u => if s/v < u then shifted k s D v u else 0) := by
    funext u
    by_cases ht : s/v < u
    · exact (ite_eq_left ht).symm
    · rw [ite_eq_right ht,shifted,ite_eq_right]
      rwa [mul_comm v u,← div_lt_iff₀ hv]
  rw [h, offset _ (div_nonneg hs hv.le),← integral_const_mul,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw => shifted_point k hs hv hw

theorem subordination (k : ℕ) {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) :
    (∫ v in Ioi 0, g (k+1) v * (exp (-(s/v)) *
      ∫ w in Ioi 0, g 0 w * ((√w / √(w+s/v))^(k+1) * exp (-(D/(w+s/v)))))) =
      exp (-(2 * √(s+D))) := by
  rw [← g_laplace (add_nonneg hs hD)]
  refine Eq.trans ?_ ((integral_integral_swap (shifted_int k hs hD)).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi fun v hv => (shifted_outer k hs hv).symm
  · exact setIntegral_congr_fun measurableSet_Ioi fun u hu => shifted_inner k hs hu
