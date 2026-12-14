import Frontiers.Pauling
/-! A double averaging argument for changing coordinates in Haar integrals. -/
noncomputable section
namespace Ice
open MeasureTheory Torus AddCircle
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddRightInvariant (volume : Measure X)] [IsProbabilityMeasure (volume : Measure X)]
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [SecondCountableTopology Y] [MeasureSpace Y] [BorelSpace Y]
  [Measure.IsAddRightInvariant (volume : Measure Y)] [IsProbabilityMeasure (volume : Measure Y)]

omit [SecondCountableTopology X] in
lemma haar_bridge (f : X → ℝ) (g : Y → ℝ) (pad : Y → X) (slice : X → Y)
    (hf : Continuous f) (hp : Continuous pad)
    (eq : ∀ x y, f (x + pad y) = g (y + slice x)) :
    (∫ x, f x) = ∫ y, g y := by
  let F (x : X) (y : Y) := f (x + pad y)
  have c : Continuous (Function.uncurry F) := hf.comp (continuous_fst.add (hp.comp continuous_snd))
  have m : Integrable (Function.uncurry F) (volume.prod volume) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have k (y : Y) : (∫ x, F x y) = ∫ x, f x := integral_add_right_eq_self f (pad y)
  have l (x : X) : (∫ y, F x y) = ∫ y, g y := by
    unfold F;simp_rw [eq];exact integral_add_right_eq_self g (slice x)
  have b := integral_integral_swap m
  simp_rw [k,l,integral_const,measureReal_univ_eq_one,one_smul] at b
  exact b.symm

lemma unit_add (x y : T) : unitZ (x+y) = unitZ x * unitZ y := by
  simp only [unitZ,fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
end Ice
