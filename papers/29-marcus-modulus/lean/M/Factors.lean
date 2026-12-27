module
public import M.Floor
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset
open scoped ComplexConjugate ComplexOrder

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D]

theorem factor_psd {A : Matrix K K ℂ} (h : A.PosSemidef) : ∃ V : K → K → ℂ, A = gram V := by
  let U : Matrix K K ℂ := h.1.eigenvectorUnitary
  let b := fun i => Real.sqrt (h.1.eigenvalues i)
  let M := realDiag b * Uᴴ
  refine ⟨fun i d => M d i,?_⟩
  change A = Mᴴ * M
  have e : realDiag b * realDiag b = realDiag h.1.eigenvalues := by
    unfold realDiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply,←Complex.ofReal_mul,b,Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  unfold M
  rw [conjTranspose_mul,conjTranspose_conjTranspose,realDiag_star,Matrix.mul_assoc,
    ←Matrix.mul_assoc (realDiag b),e,←Matrix.mul_assoc]
  exact h.1.spectral_theorem

omit [Fintype K] [DecidableEq K] in
theorem diagonal_real (W : K → D → ℂ) (i : K) :
    gram W i i = ((gram W i i).re:ℂ) := by
  rw [gram_diag,gram_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

omit [Fintype K] [DecidableEq K] in
theorem zero_column {V : K → D → ℂ} {i : K} (hi : ¬ 0 < (gram V i i).re) (j : K) :
    gram V j i = 0 := by
  rw [gram_diag] at hi
  have h : ∑ d, ‖V i d‖^2 = 0 :=
    le_antisymm (not_lt.mp hi) (sum_nonneg fun d _ => sq_nonneg _)
  have hz (d : D) : V i d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h d (mem_univ _)))
  simp [hz]

theorem permanent_zero_col {R : Type} [CommSemiring R] {M : Matrix K K R} (i : K)
    (h : ∀ j, M j i = 0) : M.permanent = 0 := by
  rw [permanent]
  exact sum_eq_zero (fun σ _ => prod_eq_zero (mem_univ i) (h (σ i)))

theorem permanent_scale {R : Type} [CommSemiring R] {A B : Matrix K K R} (r : K → R)
    (he : ∀ i j, B i j = (r i * r j) * A i j) :
    B.permanent = (∏ i, r i)^2 * A.permanent := by
  rw [permanent,permanent,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [he,prod_mul_distrib,Equiv.prod_comp σ r,sq]

theorem modulus_dominates (A : Matrix (K × Bool) (K × Bool) ℂ) :
    ‖(outerP A).permanent‖ ≤ (modulusP A).permanent := by
  rw [permanent,permanent]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_prod]
  exact le_rfl

end Modulus
