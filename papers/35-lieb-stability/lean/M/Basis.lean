module
public import M.Real
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset RCLike
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜] {D S T : Type} [Fintype D] [DecidableEq D]
  [Fintype S] [Fintype T]

def colMass (X : Matrix S D 𝕜) (d : D) : ℝ := ∑ s, ‖X s d‖ ^ 2

omit [Fintype D] [DecidableEq D] in
theorem col_nn (X : Matrix S D 𝕜) (d : D) : 0 ≤ colMass X d :=
  sum_nonneg (fun _ _ => sq_nonneg _)

omit [Fintype D] [DecidableEq D] in
theorem gram_col (X : Matrix S D 𝕜) (d : D) : (Xᴴ * X) d d = (colMass X d : 𝕜) := by
  simp only [Matrix.mul_apply,conjTranspose_apply, ← starRingEnd_apply,RCLike.conj_mul,
    ← ofReal_pow,colMass,ofReal_sum]

omit [DecidableEq D] in
theorem tr_mass (X : Matrix S D 𝕜) : mass X = re (Xᴴ * X).trace := by
  simp only [Matrix.trace,diag_apply,gram_col,map_sum,ofReal_re,colMass,mass]
  rw [sum_comm]

theorem tr_product (X : Matrix S D 𝕜) (Y : Matrix T D 𝕜) (a : D → 𝕜)
    (h : Xᴴ * X = diagonal a) :
    mass (X * Yᴴ) = ∑ d, colMass X d * colMass Y d := by
  rw [tr_mass,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ,trace_mul_comm, Matrix.mul_assoc,h]
  unfold Matrix.trace
  rw [map_sum]
  apply sum_congr rfl
  intro d _
  have e := gram_col X d
  rw [h,diagonal_apply_eq] at e
  rw [diag_apply,diagonal_mul,e,gram_col,← ofReal_mul,ofReal_re]

omit [Fintype S] [Fintype T] in
theorem rotate (X : Matrix S D 𝕜) (Y : Matrix T D 𝕜) (U : unitaryGroup D 𝕜) :
    X * Yᴴ = (X * U.val) * (Y * U.val)ᴴ := by
  have h : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.val,h,Matrix.one_mul]

theorem spectral_mass (X : Matrix S D 𝕜) (Y : Matrix T D 𝕜) :
    ∃ U : unitaryGroup D 𝕜, mass (X * Yᴴ) =
      ∑ d, colMass (X * U.val) d * colMass (Y * U.val) d := by
  let h := isHermitian_conjTranspose_mul_self X
  let U := h.eigenvectorUnitary
  refine ⟨U,?_⟩
  rw [rotate X Y U]
  apply tr_product _ _ (ofReal ∘ h.eigenvalues)
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,← Matrix.mul_assoc]
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at e
  change star U.val * _ * star (star U.val) = _ at e
  rwa [star_star] at e

theorem unitary_box (U : unitaryGroup D 𝕜) (d : D) : box 1 (fun j => U.val j d) := by
  have h : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property
  have hu : unitRows (fun i j => U.val j i) := by
    intro i
    change (U.valᴴ * U.val) i i = 1
    rw [h,one_apply_eq]
  exact hu.small d

end Modulus
