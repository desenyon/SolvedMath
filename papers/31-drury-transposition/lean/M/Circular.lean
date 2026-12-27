module
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Set

def bell (z : ℂ) := exp (-‖z‖^2)/π
def circular := (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (bell z))

theorem bell_pos (z : ℂ) : 0 < bell z := div_pos (exp_pos _) pi_pos
@[fun_prop] theorem bell_cont : Continuous bell := by unfold bell; fun_prop

theorem density_integral {X E : Type} [MeasureSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (g : X → E) :
    (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (f x))) = ∫ x, f x • g x := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _)]

theorem circular_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    (∫ z, g z ∂circular) = ∫ z, bell z • g z :=
  density_integral bell_cont.measurable (fun z => (bell_pos z).le) g

theorem circular_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    Integrable g circular ↔ Integrable (fun z => bell z • g z) := by
  rw [circular,integrable_withDensity_iff_integrable_smul' bell_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (bell_pos _).le]

theorem circular_moment (n : ℕ) :
    (∫ z : ℂ, ‖z‖^n ∂circular) = Real.Gamma (((n:ℝ)+2)/2) := by
  have hh := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=n) (by norm_num) (by linarith)
  rw [circular_integral]
  simp only [smul_eq_mul,bell,div_mul_eq_mul_div]
  rw [integral_div]
  simp only [rpow_natCast,rpow_two] at hh
  simp_rw [mul_comm (exp _) _]
  rw [hh]
  field_simp

theorem circular_even (n : ℕ) :
    (∫ z : ℂ, ‖z‖^(2*n) ∂circular) = n.factorial := by
  rw [circular_moment,show (((2*n:ℕ):ℝ)+2)/2 = n+1 by push_cast; ring, Gamma_nat_eq_factorial]

instance : IsProbabilityMeasure circular := by
  have h := circular_even 0
  simpa [integral_const,isProbabilityMeasure_iff_real] using h

theorem circular_pow (n : ℕ) : Integrable (fun z : ℂ => ‖z‖^n) circular := by
  by_contra hn
  have hh := circular_moment n
  rw [integral_undef hn] at hh
  exact (Gamma_pos_of_pos (by positivity : 0 < ((n:ℝ)+2)/2)).ne hh

theorem bell_int : Integrable bell := by
  simpa using (circular_int _).mp (integrable_const (μ:=circular) (1:ℝ))

def cloud (D : Type) [Fintype D] := Measure.pi (fun _ : D => circular)
instance (D : Type) [Fintype D] : IsProbabilityMeasure (cloud D) := by unfold cloud; infer_instance

def fog {D : Type} [Fintype D] (z : D → ℂ) := ∏ d, bell (z d)
variable {D : Type} [Fintype D]

@[fun_prop] theorem fog_cont : Continuous (fog (D:=D)) := by unfold fog; fun_prop
theorem fog_pos (z : D → ℂ) : 0 < fog z := Finset.prod_pos (fun _ _ => bell_pos _)

theorem cloud_density (D : Type) [Fintype D] :
    cloud D = volume.withDensity (fun z => ENNReal.ofReal (fog (D:=D) z)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  have hi (i : D) : Integrable bell (volume.restrict (s i)) := bell_int.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal
    (show Integrable fog _ from Integrable.fintype_prod (f:=fun _ : D => bell) hi)
    (Filter.Eventually.of_forall fun z => (fog_pos z).le)]
  unfold fog
  rw [integral_fintype_prod_eq_prod (fun _ : D => bell),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (fun z => (bell_pos z).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [circular,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal (hi i)
    (Filter.Eventually.of_forall fun z => (bell_pos z).le)]

end Modulus
