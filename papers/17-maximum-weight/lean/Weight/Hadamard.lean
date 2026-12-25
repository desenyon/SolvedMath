module

public import Mathlib.Analysis.Matrix.PosDef
public import Weight.Threshold

@[expose] public section
noncomputable section
namespace Weight
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
theorem prod_bound (a : I → ℝ) (hn : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ (Fintype.card I:ℝ) * Fintype.card I) :
    ∏ i, a i ≤ (Fintype.card I:ℝ) ^ Fintype.card I := by
  let n := (Fintype.card I:ℝ)
  have h : 0 < n := by unfold n; positivity
  have hh : ∑ i, (a i / n - 1) ≤ 0 := by
    rw [sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one, sub_nonpos]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv,div_le_iff₀ h]
    exact hs
  calc
    _ ≤ ∏ i, n * Real.exp (a i / n - 1) := by
      refine Finset.prod_le_prod₀ (fun i _ => hn i) ?_
      intro i _
      rw [mul_comm,← div_le_iff₀ h]
      simpa using Real.add_one_le_exp (a i / n - 1)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_sum]
      exact mul_le_of_le_one_right (pow_nonneg h.le _) (Real.exp_le_one_iff.mpr hh)

theorem hadamard (A : Matrix I I ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ Real.sqrt ((Fintype.card I:ℝ)^Fintype.card I) := by
  have hp := isHermitian_conjTranspose_mul_self A
  have he : (Aᴴ * A).trace ≤ (Fintype.card I:ℝ) * Fintype.card I := by
    calc
      _ ≤ ∑ _ : I, ∑ _ : I, (1:ℝ) := by
        rw [Matrix.trace]
        apply sum_le_sum
        intro i _
        simp only [diag_apply,mul_apply,conjTranspose_apply,star_trivial]
        apply sum_le_sum
        intro j _
        nlinarith [sq_abs (A j i),abs_nonneg (A j i),hA j i]
      _ = _ := by simp
  have hsum : ∑ i, hp.eigenvalues i ≤ (Fintype.card I:ℝ) * Fintype.card I := by
    rw [hp.trace_eq_sum_eigenvalues] at he
    simpa using he
  have hdet : (Aᴴ * A).det ≤ (Fintype.card I:ℝ)^Fintype.card I := by
    rw [hp.det_eq_prod_eigenvalues]
    simpa using prod_bound _ (eigenvalues_conjTranspose_mul_self_nonneg A) hsum
  rw [det_mul,det_conjTranspose, star_trivial,← sq] at hdet
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdet

omit [Nonempty I] in
theorem det_integral (A : Matrix I I ℝ) (hA : ∀ i j, ∃ n : ℤ, A i j = n) :
    ∃ z : ℤ, A.det = z := by
  choose a ha using hA
  let M : Matrix I I ℤ := Matrix.of a
  have he : A = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    exact ha i j
  exact ⟨M.det,by rw [he];exact ((Int.castRingHom ℝ).map_det M).symm⟩

end Weight
