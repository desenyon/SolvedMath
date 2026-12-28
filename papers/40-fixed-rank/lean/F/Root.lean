module
public import F.Gamma
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set

def bell (b x : ℝ) := exp (-(x^2 + (b/x)^2))

theorem bell_int (b : ℝ) : IntegrableOn (bell b) (Ioi 0) := by
  apply (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).integrableOn.mono_nonneg
  · exact Measurable.aestronglyMeasurable (by unfold bell; fun_prop)
  · exact .of_forall fun x => (exp_pos _).le
  · exact .of_forall fun x => exp_le_exp.mpr (by nlinarith [sq_nonneg (b/x)])

theorem bell_sub {b x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (fun y : ℝ => b/y) (-(b/x^2)) (Ioi 0) x := by
  have h := (hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne'
  simpa [neg_div] using! h.hasDerivWithinAt (s := Ioi 0)

theorem bell_swap {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), b/x^2 * bell b x) = ∫ x in Ioi 0, bell b x := by
  have hj : InjOn (fun x => b/x) (Ioi 0) := by
    intro x hx y hy h
    simpa only [div_div_cancel₀ hb.ne'] using congrArg (fun z => b/z) h
  have hs : (fun x => b/x) '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact div_pos hb hx
    · intro hy; exact ⟨_,div_pos hb hy, div_div_cancel₀ hb.ne'⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx => bell_sub (b := b) hx) hj (bell b)
  rw [hs] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  simp only [smul_eq_mul,abs_neg,abs_of_pos (show 0 < b/x^2 by positivity),bell,
    div_div_cancel₀ hb.ne',add_comm]

theorem bell_square {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), (1+b/x^2) * bell b x) = exp (-(2*b)) * √π := by
  let f := fun x => x - b/x
  have hder (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (1+b/x^2) (Ioi 0) x := by
    simpa [f] using! ((hasDerivAt_id' x).hasDerivWithinAt (s := Ioi 0)).sub (bell_sub (b := b) hx)
  have hj : InjOn f (Ioi 0) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    unfold f; linarith [div_le_div_of_nonneg_left hb.le (show 0 < x from hx) hxy.le]
  have hs : f '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro y
    let z := √(y^2+4*b)
    have hz : z^2 = y^2+4*b := sq_sqrt (by positivity)
    have hn : 0 ≤ z := sqrt_nonneg _
    have hp : 0 < (y+z)/2 := by nlinarith
    refine ⟨_,hp,?_⟩
    unfold f
    rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add,eq_div_iff hp.ne']
    nlinarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hj
    (fun y => exp (-(2*b)) * exp (-1*y^2))
  rw [hs,setIntegral_univ,integral_const_mul,integral_gaussian,div_one] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [smul_eq_mul,abs_of_pos (by positivity),← exp_add,bell]
  congr 2
  unfold f
  field_simp; ring

theorem bell_eval {b : ℝ} (hb : 0 < b) :
    2 * (∫ x in Ioi 0, bell b x) = exp (-(2*b)) * √π := by
  have h := bell_square hb
  have ht : IntegrableOn (fun x => (1+b/x^2)*bell b x) (Ioi 0) :=
    by
      by_contra hi
      rw [integral_undef hi] at h
      exact (show 0 < exp (-(2*b))*√π by positivity).ne h
  have hz : IntegrableOn (fun x => b/x^2*bell b x) (Ioi 0) := by
    convert ht.sub (bell_int b) using 1
    funext x; simp [add_mul]
  simp only [add_mul,one_mul] at h
  rw [integral_add (bell_int b) hz,bell_swap hb,← two_mul] at h
  exact h

theorem g_laplace {s : ℝ} (hs : 0 ≤ s) :
    (∫ w in Ioi 0, g 0 w * exp (-(s/w))) = exp (-(2*√s)) := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,g_total]
  have hb := sqrt_pos.mpr h
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ)<2)]
  have he : (∫ x in Ioi 0, (2/√π)*bell (√s) x) = exp (-(2*√s)) := by
    rw [integral_const_mul,div_mul_eq_mul_div,bell_eval hb,mul_div_cancel_right₀ _ (by positivity)]
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [show (2:ℝ)-1=1 by norm_num, rpow_one,rpow_two,g_zero,sqrt_sq hx.le,bell,div_pow,
    sq_sqrt h.le, neg_add,exp_add,smul_eq_mul]
  field_simp
