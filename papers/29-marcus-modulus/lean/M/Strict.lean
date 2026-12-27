module
public import M.Congruence

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset

variable {I D : Type} [Fintype I] [LinearOrder I] [Fintype D]
    {V : I × Bool → D → ℂ}

theorem scale_factors (V : I × Bool → D → ℂ) {r : I × Bool → ℝ} (hr : ∀ k, 0 < r k) :
    ∃ q : ℝ, 0 < q ∧
      (gram (stretch V r)).permanent = (q:ℂ) * (gram V).permanent ∧
      (outerP (gram (stretch V r))).permanent = (q:ℂ) * (outerP (gram V)).permanent ∧
      (modulusP (gram (stretch V r))).permanent = q * (modulusP (gram V)).permanent := by
  have hp : (∏ k, r k) = ∏ i, pairScale r i := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,pairScale,mul_comm]
  refine ⟨(∏ k, r k)^2,sq_pos_of_pos (prod_pos (fun k _ => hr k)),?_,?_,?_⟩
  · rw [permanent_scale (fun k => (r k:ℂ)) (stretched V r),Complex.ofReal_pow,
      Complex.ofReal_prod]
  · rw [hp,permanent_scale (fun i => (pairScale r i:ℂ)) (block_stretched V r),
      Complex.ofReal_pow,Complex.ofReal_prod]
  rw [hp,permanent_scale (pairScale r) (modulus_stretched hr V)]

omit [Fintype I] in
theorem outer_one (h : frame V) (he : gram V = 1) : outerP (gram V) = 1 := by
  ext i j : 1
  by_cases hij : i = j
  · subst j; rw [outer_diag h,one_apply_eq]
  rw [outerP_expr,he]
  simp [hij]

theorem positive_case [Nonempty D] [DecidableEq D] (hd : ∀ i, (blk (gram V) i i).IsDiag)
    (hp : ∀ k, 0 < (gram V k k).re) :
    (modulusP (gram V)).permanent ≤ (gram V).permanent.re ∧
    ((gram V).permanent.re ≤ (modulusP (gram V)).permanent → splitBlocks (gram V)) ∧
    (splitBlocks (gram V) → (gram V).permanent = (outerP (gram V)).permanent) := by
  obtain ⟨r,hr,h⟩ := normalizer hd hp
  obtain ⟨q,hq,hA,hG,hC⟩ := scale_factors V hr
  have ha : (gram (stretch V r)).permanent.re = q * (gram V).permanent.re := by
    simp [hA,Complex.mul_re]
  obtain ⟨h₁,h₂⟩ := unit_estimate h
  rw [ha,hC] at h₁ h₂
  refine ⟨(mul_le_mul_iff_right₀ hq).mp h₁,fun he =>
    (separation_iff hr h).mpr (h₂ (mul_le_mul_of_nonneg_left he hq.le)),?_⟩
  intro hs
  have e := (separation_iff hr h).mp hs
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq.ne')
  rw [←hA,←hG,outer_one h e,e,permanent_one,permanent_one]

theorem vanishing_case (hp : ¬∀ k, 0 < (gram V k k).re) :
    (gram V).permanent = 0 ∧ (outerP (gram V)).permanent = 0 ∧
    (modulusP (gram V)).permanent = 0 := by
  push Not at hp
  obtain ⟨⟨i,a⟩,ha⟩ := hp
  have hz := zero_column (not_lt.mpr ha)
  have ho (j : I) : outerP (gram V) j i = 0 := by
    rw [outerP_expr]
    cases a <;> simp only [hz,mul_zero,zero_mul,add_zero]
  refine ⟨permanent_zero_col _ hz,permanent_zero_col i ho,permanent_zero_col i (fun j => ?_)⟩
  change ‖outerP _ _ _‖ = _
  rw [ho,norm_zero]

end Modulus
