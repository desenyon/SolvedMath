module
public import L.ArcRoot
public import L.Density
@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory Filter

def clipped (R : ℝ → ℝ → ℝ) (s : ℝ) := (coreAt s).indicator (R s)

structure Profile (R : ℝ → ℝ → ℝ) : Prop where
  ct : ∀ s ∈ Ioo (0:ℝ) 4, ContinuousOn (R s) (coreAt s)
  pos : ∀ s ∈ Ioo (0:ℝ) 4, ∀ p ∈ coreAt s, 0 ≤ R s p
  order : ∀ s ∈ Ioo (0:ℝ) 4, ∀ t ∈ Ioo (0:ℝ) 4,
    s < t → ∀ p ∈ coreAt t, R t p ≤ R s p
  primitive : ∀ (b : ℕ) s, s ∈ Ioo (0:ℝ) 4 →
    ∃ H : ℝ → ℝ, ContinuousOn H (spanAt s) ∧
      (∀ p ∈ coreAt s, HasDerivAt H (-(p^b * R s p)) p) ∧
      H (-boundary s) - H (boundary s) = cutTrace b s

theorem core_nested {s t : ℝ} (hs : s ∈ Ioo 0 4) (ht : t ∈ Ioo 0 4) (hst : s < t) :
    spanAt t ⊆ coreAt s := by
  intro p hp
  have h := boundary_subset ht hp
  exact (within_boundary hs h).mpr (hst.trans_le ((boundary_closed ht h).mp hp))

namespace Profile
variable {R : ℝ → ℝ → ℝ} (h : Profile R)
include h

theorem measurable {s : ℝ} (hs : s ∈ Ioo 0 4) : Measurable (clipped R s) := by
  have e : clipped R s = (coreAt s).piecewise (R s) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ coreAt s <;> simp [clipped,hp]
  rw [e]
  exact (h.ct s hs).measurable_piecewise (g:=fun _ => 0) continuousOn_const measurableSet_Ioo

theorem nonneg {s : ℝ} (hs : s ∈ Ioo 0 4) (p : ℝ) : 0 ≤ clipped R s p := by
  by_cases hp : p ∈ coreAt s
  · rw [clipped,indicator_of_mem hp];exact h.pos s hs p hp
  rw [clipped,indicator_of_notMem hp]

theorem dec (p : ℝ) : AntitoneOn (fun s => clipped R s p) (Ioo 0 4) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he|he
  · rw [he]
  by_cases hp : p ∈ coreAt t
  · have hq := core_nested hs ht he (core_sub _ hp)
    simp only [clipped,indicator_of_mem hp,indicator_of_mem hq]
    exact h.order s hs t ht he p hp
  change clipped R t p ≤ clipped R s p
  rw [clipped,indicator_of_notMem hp]
  exact h.nonneg hs p

theorem bounded {s : ℝ} (hs : s ∈ Ioo 0 4) : ∃ C, ∀ p, ‖clipped R s p‖ ≤ C := by
  have h₁ := half_pos hs.1
  have h₂ := half_lt_self hs.1
  have ht : s/2 ∈ Ioo (0:ℝ) 4 := ⟨h₁,h₂.trans hs.2⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.ct _ ht).mono (core_nested ht hs h₂))
  refine ⟨max C 0,fun p => ?_⟩
  by_cases hp : p ∈ coreAt s
  · rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg hs p),clipped,indicator_of_mem hp]
    exact (h.order _ ht _ hs h₂ p hp).trans ((le_abs_self _).trans
      ((hC p (core_sub _ hp)).trans (le_max_left _ _)))
  rw [clipped,indicator_of_notMem hp,norm_zero]
  exact le_max_right _ _

theorem moment (b : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 4) :
    (∫ p in Ioo (-1:ℝ) 1, p^b * clipped R s p) = cutTrace b s := by
  obtain ⟨H,hc,hd,he⟩ := h.primitive b s hs
  have hh := (boundary_mem hs).1
  have hle := neg_le_self hh.le
  have hi : IntervalIntegrable (fun p => p^b * clipped R s p) volume (-boundary s) (boundary s) := by
    obtain ⟨C,hC⟩ := h.bounded hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine (integrable_const C).mono' (by exact ((measurable_id.pow_const b).mul
      (h.measurable hs)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    have ho := boundary_subset hs (Ioc_subset_Icc_self hp)
    have ha := pow_le_one₀ (abs_nonneg p) (abs_lt.mpr ho).le (n:=b)
    rw [norm_mul,Real.norm_eq_abs (p^b),abs_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hC _)
  have e : (∫ p in -boundary s..boundary s, p^b * clipped R s p) =
      (-H) (boundary s) - (-H) (-boundary s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc.neg ?_ hi
    intro p hp
    rw [clipped,indicator_of_mem (show p ∈ coreAt s from hp)]
    simpa using! (hd p hp).neg
  rw [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo] at e
  have hg : (fun p => p^b * clipped R s p) =
      (coreAt s).indicator (fun p => p^b * R s p) := by
    funext p
    by_cases hp : p ∈ coreAt s <;> simp [clipped,hp]
  rw [hg,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right
    ((core_sub _).trans (boundary_subset hs))]
  rw [hg,setIntegral_indicator measurableSet_Ioo,inter_self,Pi.neg_apply,Pi.neg_apply] at e
  linarith
theorem density : Density (clipped R) := by
  refine ⟨fun _ hs => h.measurable hs,?_,fun _ hs p _ => h.nonneg hs p,fun p _ => h.dec p,
    fun b _ hs => h.moment b hs⟩
  intro s hs
  obtain ⟨C,hC⟩ := h.bounded hs
  exact (integrable_const C).mono' (h.measurable hs).aestronglyMeasurable (Eventually.of_forall hC)

theorem interior (m : ℕ) : Interior m := h.density.interior m
end Profile
end Lag
