import Frontiers.Deficits
import Frontiers.EntropyBound

/-! Quadratic majorization of the two graph integrands. We sum over
ordered pairs of colors. Each unordered pair contributes twice. -/
noncomputable section
namespace Torus
open Stars AddCircle Finset MeasureTheory Real
open scoped ComplexConjugate
variable {C V E : Type} [Fintype C] [Fintype V] [Fintype E]

def dispersion (f : C → ℂ) := ∑ a, ∑ b, ‖f a - f b‖^2
def cost (f : C → ℂ) := dispersion f / (4*(Fintype.card C:ℝ)^2)

lemma pair_identity (f : C → ℂ) (h : ∀ a, ‖f a‖ = 1) :
    dispersion f = 2*(Fintype.card C:ℝ)^2 - 2*‖∑ a, f a‖^2 := by
  have r : ‖∑ a, f a‖^2 = ∑ a, ∑ b, (f a * conj (f b)).re := by
    have v := congrArg Complex.re (Complex.mul_conj (∑ a, f a))
    rw [sum_comm]
    simpa only [Complex.ofReal_re,map_sum,sum_mul,mul_sum,Complex.re_sum,
      Complex.normSq_eq_norm_sq] using v.symm
  rw [r,dispersion]
  have e (a b : C) : ‖f a - f b‖^2 = 2 - 2 * (f a * conj (f b)).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,h,h];ring
  simp_rw [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma majorize [Nonempty C] (f : C → ℂ) (h : ∀ a, ‖f a‖ = 1) :
    ‖(∑ a, f a) / (Fintype.card C : ℂ)‖ ≤ exp (-cost f) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [norm_div,Complex.norm_natCast,div_pow,sq (exp _),← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [cost,pair_identity f h]
  have p : 0 < (Fintype.card C : ℝ) := by positivity
  apply le_of_eq;field_simp;ring

/-- Rotation identifies phase dispersion with squared distance in the
embedded torus, including complex conjugation for the opposite sign. -/
lemma rotation (a b c d : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a*c - b*d‖ = ‖a*conj b - d*conj c‖ := by
  have eb : b * conj b = 1 := by rw [Complex.mul_conj',hb];simp
  have ec : c * conj c = 1 := by rw [Complex.mul_conj',hc];simp
  have z : (a*c - b*d) * (conj b * conj c) = a*conj b - d*conj c := by
    calc
      _ = a*conj b*(c*conj c) - d*conj c*(b*conj b) := by ring
      _ = _ := by rw [eb,ec,mul_one,mul_one]
  rw [← z,norm_mul,norm_mul (conj b),Complex.norm_conj,Complex.norm_conj,hb,hc,mul_one,mul_one]

lemma quadratic_integral {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasureSpace X]
    [BorelSpace X] [IsFiniteMeasure (volume : Measure X)] [Nonempty C] (f : (X) → E → C → ℂ)
    (h : ∀ z e c, ‖f z e c‖ = 1) (hc : ∀ e c, Continuous (fun z => f z e c)) :
    (∫ z : X, ∏ e, ‖(∑ c, f z e c)/(Fintype.card C : ℂ)‖) ≤
      ∫ z : X, exp (-(∑ e, cost (f z e))) := by
  have cont : Continuous (fun z => exp (-(∑ e, cost (f z e)))) := by
    apply Continuous.rexp;apply Continuous.neg;apply continuous_finset_sum
    intro e _
    apply Continuous.div_const
    apply continuous_finset_sum;intro a _
    apply continuous_finset_sum;intro b _
    exact ((hc e a).sub (hc e b)).norm.pow _
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
    prod_nonneg fun _ _ => norm_nonneg _) (cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  apply Filter.Eventually.of_forall;intro z
  simp only [← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => majorize _ (h z e)

lemma unit_norm (x : T) : ‖unitZ x‖ = 1 := by simp [unitZ,Circle.norm_coe]
lemma unit_cont : Continuous unitZ := (fourier _).continuous
variable (G : Host V E)

def colored (z : V × C → T) (e : E) (c : C) :=
  unitZ (z (G.a e,c)) * unitZ (z (G.b e,c))
theorem color_quadratic (C : Type) [Fintype C] [Nonempty C] :
    colorIntegral G C ≤ ∫ z : V × C → T, exp (-(∑ e, cost (colored G z e))) := by
  apply quadratic_integral (colored G)
  · intros;simp [colored,norm_mul,unit_norm]
  intro e c
  have h (i : V) : Continuous (fun z : V × C → T => z (i,c)) := continuous_apply _
  exact (unit_cont.comp (h (G.a e))).mul (unit_cont.comp (h (G.b e)))

def binary (z : V → T) (e : E) (b : Bool) :=
  unitZ (z (if b then G.a e else G.b e))
omit [Fintype V] [Fintype E] in
lemma two_cost (z : V → T) (e : E) :
    cost (binary G z e) = ‖unitZ (z (G.a e)) - unitZ (z (G.b e))‖^2 / 8 := by
  simp [cost,dispersion,Fintype.sum_bool,binary,norm_sub_rev (unitZ (z (G.b e)))];ring
theorem orientation_quadratic :
    orientIntegral G ≤ ∫ z : V → T, exp (-(∑ e,
      ‖unitZ (z (G.a e)) - unitZ (z (G.b e))‖^2 / 8)) := by
  have a := quadratic_integral (binary G) (by intros;apply unit_norm)
    (fun _ _ => unit_cont.comp (continuous_apply _))
  simpa [orientIntegral,orientKernel,two_cost,Fintype.sum_bool,binary,add_comm] using a
end Torus
