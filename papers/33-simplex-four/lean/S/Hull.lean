module
public import S.Harmonic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Four
open Real Set MeasureTheory Filter
open scoped ENNReal

abbrev U := Icc (0:ℝ) (1/100)
abbrev UnitSeg := Icc (0:ℝ) 1
def K (t : UnitSeg) (u : U) := (1-(t:ℝ)*u)⁻¹
def H (t : UnitSeg) (u : U) := (1-(u:ℝ))/(1-(t:ℝ)*u)
def hull (f : UnitSeg → U → ℝ) := closure (convexHull ℝ (range f))

theorem hull_closed (f : UnitSeg → U → ℝ) : IsClosed (hull f) := isClosed_closure
theorem hull_convex (f : UnitSeg → U → ℝ) : Convex ℝ (hull f) :=
  (convex_convexHull ℝ (range f)).closure
theorem hull_pt (f : UnitSeg → U → ℝ) (t : UnitSeg) : f t ∈ hull f :=
  subset_closure (subset_convexHull ℝ _ (mem_range_self t))

theorem mean_mem {s : Set (U → ℝ)} (hc : Convex ℝ s) (hs : IsClosed s)
    (f : ℝ → U → ℝ) (hf : Continuous (Function.uncurry f)) (hm : ∀ x, f x ∈ s) :
    (fun u => mean fun x => f x u) ∈ s := by
  let g : C(ℝ × U,ℝ) := ⟨_,hf⟩
  let S : Set C(U,ℝ) := {h | (fun u => h u) ∈ s}
  have hS : IsClosed S := hs.preimage (show Continuous (fun h : C(U,ℝ) => fun u => h u)
    from continuous_pi fun u => by fun_prop)
  have hv : Convex ℝ S := by
    intro a ha b hb x y hx hy hxy
    exact hc (show (fun u => a u) ∈ s from ha) (show (fun u => b u) ∈ s from hb) hx hy hxy
  have hp : 0 < 2*π := by positivity
  have hi : IntegrableOn g.curry (Ioc (0:ℝ) (2*π)) volume :=
    (g.curry.continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := hv.set_average_mem hS (by rw [Real.volume_Ioc];simp [pi_pos])
    (by rw [Real.volume_Ioc];finiteness)
    (Eventually.of_forall fun x => show g.curry x ∈ S from hm x) hi
  rw [setAverage_eq,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hp.le] at h
  convert (show (fun u => ((2*π)⁻¹ • ∫ x in Ioc (0:ℝ) (2*π), g.curry x) u) ∈ s from h) using 1
  funext u
  rw [mean,intervalIntegral.integral_of_le hp.le,ContinuousMap.smul_apply,
    ContinuousMap.integral_apply hi,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem h_lower {f : U → ℝ} (hf : f ∈ hull H) (u : U) : 1/2 ≤ f u := by
  let S : Set (U → ℝ) := {g | 1/2 ≤ g u}
  have hv : Convex ℝ S := by
    intro a ha b hb x y hx hy hxy
    change 1/2 ≤ x*a u+y*b u
    change 1/2 ≤ a u at ha
    change 1/2 ≤ b u at hb
    nlinarith
  have hs : IsClosed S := isClosed_le continuous_const (continuous_apply u)
  apply closure_minimal (convexHull_min _ hv) hs hf
  rintro _ ⟨t,rfl⟩
  change 1/2 ≤ H t u
  rw [H,le_div_iff₀ (small_pos t.property u.property)]
  linarith [mul_nonneg t.property.1 u.property.1,u.property.2]

theorem extend_inv
    (h : ∀ f ∈ convexHull ℝ (range H), (fun u => (f u)⁻¹) ∈ hull K)
    {f : U → ℝ} (hf : f ∈ hull H) : (fun u => (f u)⁻¹) ∈ hull K := by
  have hc : ContinuousAt (fun g : U → ℝ => fun u => (g u)⁻¹) f :=
    continuousAt_pi.mpr (fun u => (continuous_apply u).continuousAt.inv₀
      (show f u ≠ 0 by linarith [h_lower hf u]))
  have hs : (fun g : U → ℝ => fun u => (g u)⁻¹) '' convexHull ℝ (range H) ⊆ hull K :=
    image_subset_iff.mpr (fun {g} hg => h g hg)
  exact closure_minimal hs (hull_closed K) (mem_closure_image hc hf)
end Four
