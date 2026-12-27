module
public import L.Assembly
@[expose] public section
noncomputable section
namespace Lag
open MeasureTheory Set

structure Density (ρ : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ s ∈ Ioo (0:ℝ) 4, Measurable (ρ s)
  int : ∀ s ∈ Ioo (0:ℝ) 4, IntegrableOn (ρ s) (Ioo (-1) 1)
  pos : ∀ s ∈ Ioo (0:ℝ) 4, ∀ p ∈ Ioo (-1:ℝ) 1, 0 ≤ ρ s p
  dec : ∀ p ∈ Ioo (-1:ℝ) 1, AntitoneOn (fun s => ρ s p) (Ioo 0 4)
  calc_moment : ∀ (b : ℕ) s, s ∈ Ioo (0:ℝ) 4 →
    (∫ p in Ioo (-1:ℝ) 1, p^b * ρ s p) = cutTrace b s

def graphCut (ρ : ℝ → ℝ → ℝ) (s : ℝ) :=
  regionBetween (fun _ => 0) (ρ s) (Ioo (-1:ℝ) 1)

def plane : Measure (ℝ × ℝ) := volume.prod volume

def horizontal (p : ℝ × ℝ) := max (-2) (min 2 (2*p.1))

theorem horizontal_bd (p) : horizontal p ∈ Icc (-2) 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem horizontal_meas : Measurable horizontal := by unfold horizontal;fun_prop

namespace Density
variable {ρ : ℝ → ℝ → ℝ} (h : Density ρ)
include h

theorem graph_meas {s : ℝ} (hs : s ∈ Ioo 0 4) : MeasurableSet (graphCut ρ s) :=
  measurableSet_regionBetween measurable_const (h.meas s hs) measurableSet_Ioo

theorem graph_size {s : ℝ} (hs : s ∈ Ioo 0 4) : plane (graphCut ρ s) < ⊤ := by
  rw [plane,graphCut,volume_regionBetween_eq_integral
    integrableOn_zero (h.int s hs) measurableSet_Ioo (h.pos s hs)]
  exact ENNReal.ofReal_lt_top

theorem graph_moment (b : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 4) :
    (∫ p in graphCut ρ s, horizontal p^b ∂plane) = 2^b * cutTrace b s := by
  let f := fun p => horizontal p^b
  have hm := h.graph_meas hs
  have hi : IntegrableOn f (graphCut ρ s) plane := by
    have : IsFiniteMeasure (plane.restrict (graphCut ρ s)) :=
      isFiniteMeasure_restrict.mpr (h.graph_size hs).ne
    refine (integrable_const ((2:ℝ)^b)).mono' (horizontal_meas.pow_const b).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (horizontal_bd p)) _
  have hif : Integrable ((graphCut ρ s).indicator f) plane := hi.integrable_indicator hm
  change (∫ p in graphCut ρ s, f p ∂volume.prod volume) = _
  rw [←integral_indicator hm,integral_prod _ hif,←h.calc_moment _ _ hs,
    ←integral_const_mul,←integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ Ioo (-1:ℝ) 1
  · have he : (fun y => (graphCut ρ s).indicator f (x,y)) =
        (Ioo 0 (ρ s x)).indicator (fun _ => (2*x)^b) := by
      have hx' : max (-2) (min 2 (2*x)) = 2*x := by
        rw [min_eq_right (by linarith [hx.2]),max_eq_right (by linarith [hx.1])]
      funext y
      simp [indicator,graphCut,regionBetween,hx.1,hx.2,f,horizontal,hx']
    rw [he,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
      sub_zero,max_eq_left (h.pos _ hs _ hx),indicator_of_mem hx,smul_eq_mul,mul_pow]
    ring
  simp only [mem_Ioo] at hx
  simp [graphCut,regionBetween,indicator,hx]

theorem nested : Nested plane horizontal (graphCut ρ) := by
  refine ⟨horizontal_meas,horizontal_bd,fun _ hs => h.graph_meas hs,fun _ hs => h.graph_size hs,
    ?_,fun b _ hs => h.graph_moment b hs⟩
  intro s hs t ht hst p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.trans_le (h.dec _ hp.1 hs ht hst)⟩

theorem interior (m : ℕ) : Interior m := h.nested.interior m
end Density
end Lag
