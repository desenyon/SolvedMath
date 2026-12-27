module
public import M.Wick

@[expose] public section
noncomputable section
namespace Modulus
open MeasureTheory Real Finset

theorem expect_log {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : ∀ x, 0 < f x) (hi : Integrable f μ)
    (hl : Integrable (fun x => log (f x)) μ) :
    (∫ x, log (f x) ∂μ) ≤ log (∫ x, f x ∂μ) := by
  let a := ∫ x, f x ∂μ
  have hp : 0 < a := by
    rw [show a = ∫ x, f x ∂μ from rfl, integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi]
    simp [Function.support,(hf _).ne']
  have hh : (∫ x, log (f x) - log a ∂μ) ≤ ∫ x, f x/a - 1 ∂μ := by
    apply integral_mono (hl.sub' (integrable_const _)) ((hi.div_const a).sub' (integrable_const _))
    intro x
    dsimp only
    rw [←log_div (hf x).ne' hp.ne']
    exact log_le_sub_one_of_pos (div_pos (hf x) hp)
  rw [integral_sub hl (integrable_const _),integral_sub (hi.div_const a) (integrable_const _),
    integral_div,integral_const,integral_const,probReal_univ,one_smul,one_smul,
    div_self hp.ne'] at hh
  exact sub_nonpos.mp (hh.trans_eq (sub_self _))

variable {D : Type} [Fintype D]

theorem average_logWarp {x : ℝ} (hx : 0 < x) {v : D → ℂ} (hv : normalized v) :
    Integrable (fun z => logWarp x (‖observe v z‖^2)) (cloud D) ∧
    (∫ z, logWarp x (‖observe v z‖^2) ∂cloud D) = phi x := by
  have h : (∫ z, adjusted x (‖observe v z‖^2) ∂cloud D) =
      x*(1-damp x) + tail (beta x) := by
    rw [marginal hv (fun t => adjusted x (‖t‖^2)),radial_integral,(adjMean hx).2]
  have hi : Integrable (fun z => adjusted x (‖observe v z‖^2)) (cloud D) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (add_pos_of_pos_of_nonneg (mul_pos hx (sub_pos.mpr (damp_lt hx)))
      (tail_nonneg (beta_pos hx))).ne h
  constructor
  · simpa [adjusted] using hi.sub' (integrable_const (log (1+x)))
  rw [marginal hv (fun t => logWarp x (‖t‖^2)),radial_integral,(logMean hx).2]

theorem normalize_row {x : ℝ} (hx : 0 < x) (v : D → ℂ)
    (hv : (∑ d, ‖v d‖^2) = 1+x) :
    ∃ u : D → ℂ, normalized u ∧ ∀ z, ‖observe v z‖^2 = (1+x)*‖observe u z‖^2 := by
  let r := √(1+x)
  have hr : 0 < r := sqrt_pos_of_pos (by linarith)
  have hr' : r^2 = 1+x := sq_sqrt (by linarith)
  let u := fun d => v d / (r:ℂ)
  have hu : (∑ d, ‖u d‖^2) = 1 := by
    simp only [u,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_pow,
      ←sum_div,hv,hr',div_self (by positivity : 1+x ≠ 0)]
  refine ⟨u,?_,fun z => ?_⟩
  · unfold normalized
    have he := congrArg Complex.ofReal hu
    simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_one] at he
    simpa [mul_comm] using he
  have e : observe u z = observe v z / (r:ℂ) := by
    simp only [observe,u,div_mul_eq_mul_div,←sum_div]
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_pow,hr',mul_div_cancel₀]
  positivity

end Modulus
