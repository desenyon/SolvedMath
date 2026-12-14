import Frontiers.Squares
import Frontiers.Site
/-! Integrate one graph variable by averaging its translates.
Keeping the original product space avoids changes of coordinates. -/
noncomputable section
namespace Ice
open Finset Matrix Real MeasureTheory Torus AddCircle
scoped instance probCircle : IsProbabilityMeasure (volume : Measure T) where
  measure_univ := by rw [volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul,measure_univ]

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure X)]
variable {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]

def shiftAt (i : V) (x : V → X) (y : X) := x + Pi.single i y
lemma integral_step (i : V) (f g : (V → X) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, (∫ y, f (shiftAt i x y)) ≤ g x) :
    (∫ x, f x) ≤ ∫ x, g x := by
  let F (x : V → X) (y : X) := f (shiftAt i x y)
  have c : Continuous (Function.uncurry F) :=
    hf.comp (continuous_fst.add ((continuous_single i).comp continuous_snd))
  have m : Integrable (Function.uncurry F) (volume.prod volume) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ x, ∫ y, F x y) = ∫ x, f x := by
    rw [integral_integral_swap m]
    have k (y : X) : (∫ x, F x y) = ∫ x, f x :=
      integral_add_right_eq_self f (Pi.single i y : V → X)
    simp_rw [k,integral_const,measureReal_univ_eq_one,one_smul]
  rw [← e]
  exact integral_mono m.integral_prod_left
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

section
variable {Y : Type}
def siteDensity (U : C → Y → ℂ) (p : ℝ) (z : C → ℂ) (y : Y) :=
  exp (-(p * ∑ c, ‖U c y - z c‖ ^ 2) / 8)
def energy (U : C → Y → ℂ) (S : Finset V) (M N : Matrix V V ℝ) (x : V → Y) :=
  ∑ c, plane S M N (fun j => U c (x j))
def density (U : C → Y → ℂ) (S : Finset V) (M N : Matrix V V ℝ) (x : V → Y) :=
  exp (-(energy U S M N x) / 8)
omit [Fintype V] [DecidableEq V] in
lemma density_cont [TopologicalSpace Y] (U : C → Y → ℂ) (hc : ∀ c, Continuous (U c))
    (S : Finset V) (M N : Matrix V V ℝ) : Continuous (density U S M N) := by
  have Uc (c) (j : V) : Continuous (fun x : V → Y => U c (x j)) := (hc c).comp (continuous_apply j)
  unfold density energy plane quad
  apply Continuous.rexp;apply Continuous.div_const;apply Continuous.neg
  apply continuous_finset_sum;intro c _
  apply Continuous.add <;> apply continuous_finset_sum <;> intro j _ <;>
    apply continuous_finset_sum <;> intro k _
  · exact (continuous_const.mul (Complex.continuous_re.comp (Uc c j))).mul (Complex.continuous_re.comp (Uc c k))
  exact (continuous_const.mul (Complex.continuous_im.comp (Uc c j))).mul (Complex.continuous_im.comp (Uc c k))
end

def SiteBound (U : C → X → ℂ) (L r B : ℝ) :=
  ∀ p, 0 < p → ∀ z, (∫ y, siteDensity U p z y) ≤ exp (logCost L r B p)

theorem single_integral (U : C → X → ℂ) (hc : ∀ c, Continuous (U c))
    {L r B : ℝ} (siteB : SiteBound U L r B)
    {M N : Matrix V V ℝ} {S : Finset V} {i : V}
    (h : Pair M N (insert i S)) (hi : i ∉ S) (p : 0 < M i i) :
    (∫ x, density U (insert i S) M N x) ≤
      exp (logCost L r B (M i i)) * ∫ x, density U S (update M i) (update N i) x := by
  rw [← integral_const_mul]
  apply integral_step i _ _ (density_cont _ hc _ _ _)
    (continuous_const.mul (density_cont _ hc _ _ _))
  intro x
  let z := fun c => center S M N i (fun j => U c (x j))
  let t := density U S (update M i) (update N i) x
  let g := siteDensity U (M i i) z
  have cg : Continuous g := by
    apply Continuous.rexp;apply Continuous.div_const;apply Continuous.neg
    apply continuous_const.mul;apply continuous_finset_sum;intro c _
    exact ((hc c).sub continuous_const).norm.pow _
  have k (y : X) : density U (insert i S) M N (shiftAt i x y) ≤ g (x i + y) * t := by
    have e (c) := plane_step h hi p (fun j => U c (x j)) (fun j => U c (shiftAt i x y j))
      (by intro j hj;have b : j ≠ i := by rintro rfl;contradiction
          simp [shiftAt,Pi.single_eq_of_ne b])
    have b := sum_le_sum (s:=univ) fun c _ => e c
    have eq : shiftAt i x y i = x i + y := by simp [shiftAt]
    simp only [eq,sum_add_distrib,← mul_sum] at b
    unfold g t density siteDensity
    rw [← exp_add,Real.exp_le_exp]
    unfold z energy;linarith only [b]
  have bound := integral_mono_of_nonneg (μ:=volume) (f:=fun y => density U (insert i S) M N (shiftAt i x y))
    (g:=fun y => g (x i + y)*t) (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (((cg.comp (continuous_const.add continuous_id)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall k)
  rw [integral_mul_const,integral_add_left_eq_self g] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (siteB _ p z) (exp_pos _).le)
end Ice
