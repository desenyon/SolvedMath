module
public import S.Bridge
public import S.Measure
@[expose] public section
noncomputable section
namespace Four
open Real Set MeasureTheory

theorem mean_ct {X : Type} [TopologicalSpace X] (f : X → ℝ → ℝ)
    (h : Continuous (Function.uncurry f)) : Continuous fun x => mean (f x) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) h (continuous_const (y:=2*π))).div_const _

theorem generating_rep (u : U) :
    generating u = mean fun x => mean fun z => harmonic (sin x^2) (low z) u := by
  have e (x : ℝ) := term_change (high_mem x) u.property
  unfold generating
  simp_rw [e]
  rw [mean_swap (fun z x => term (sin x^2) (high z) u)]
  · simp_rw [harmonic_change (sin_mem _) u.property]
  unfold Function.uncurry term
  apply Continuous.inv₀
  · unfold radicand;fun_prop
  exact fun p => (sqrt_pos.mpr (radicand_pos (sin_mem p.2) (high_mem p.1) u.property)).ne'

theorem harmonic_ct {X : Type} [TopologicalSpace X]
    (y v : X → ℝ) (u : X → U) (hy : Continuous y) (hv : Continuous v) (hu : Continuous u)
    (iy : ∀ x, y x ∈ UnitSeg) (iv : ∀ x, v x ∈ UnitSeg) :
    Continuous fun x => harmonic (y x) (v x) (u x) := by
  unfold harmonic
  apply Continuous.inv₀
  · unfold bridge;fun_prop
  exact fun p => (sqrt_pos.mpr (mul_pos (small_pos (iv p) (u p).property)
    (bridge_pos (iy p) (iv p) (u p).property))).ne'

theorem generating_mem : (fun u : U => generating u) ∈ hull K := by
  simp_rw [generating_rep]
  refine mean_mem (hull_convex K) (hull_closed K)
    (fun x u => mean fun z => harmonic (sin x^2) (low z) u) ?_ ?_
  · apply mean_ct (fun (p : ℝ × U) z => harmonic (sin p.1^2) (low z) p.2)
    exact harmonic_ct (fun p : (ℝ × U) × ℝ => sin p.1.1^2) (fun p => low p.2) (fun p => p.1.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => sin_mem _) (fun _ => low_mem _)
  intro x
  refine mean_mem (hull_convex K) (hull_closed K)
    (fun z u => harmonic (sin x^2) (low z) u) ?_
    (fun z => harmonic_mem ⟨_,sin_mem x⟩ ⟨_,low_mem z⟩)
  exact harmonic_ct (fun _ : ℝ × U => sin x^2) (fun p => low p.1) Prod.snd
    continuous_const (by fun_prop) continuous_snd (fun _ => sin_mem _) (fun _ => low_mem _)

theorem representation : ∃ μ : ProbabilityMeasure UnitSeg, ∀ u : U,
    transform μ u = generating u := by
  obtain ⟨μ,hμ⟩ := represents generating_mem
  exact ⟨μ,fun u => congrFun hμ u⟩
end Four
