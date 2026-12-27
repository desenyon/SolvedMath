module
public import Mathlib.Analysis.Matrix.Spectrum
public import M.Tensors

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset
open scoped ComplexConjugate

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]

def realDiag (w : K → ℝ) : Matrix K K ℂ := diagonal (Complex.ofReal ∘ w)

omit [Fintype K] in
theorem realDiag_star (w : K → ℝ) : (realDiag w)ᴴ = realDiag w := by
  simp [realDiag,Function.comp_def]

omit [Fintype D] [DecidableEq D] in
theorem diag_eval (w : K → ℝ) (M : Matrix D K ℂ) (d : D) :
    (M * realDiag w * Mᴴ) d d = ((∑ i, ‖M d i‖^2 * w i : ℝ) : ℂ) := by
  rw [mul_apply,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [realDiag,mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,
    Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  rfl

theorem spectral_rotate (M : Matrix D K ℂ) (w : K → ℝ) :
    ∃ (N : Matrix D K ℂ) (l : D → ℝ), Nᴴ * N = Mᴴ * M ∧
      N * realDiag w * Nᴴ = realDiag l := by
  let A := M * realDiag w * Mᴴ
  have ha : A.IsHermitian := by
    unfold IsHermitian A
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,realDiag_star,Matrix.mul_assoc]
  let U : Matrix D D ℂ := ha.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp ha.eigenvectorUnitary.property
  have he : Uᴴ * A * U = realDiag ha.eigenvalues := by
    have h := ha.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  refine ⟨Uᴴ*M,ha.eigenvalues,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ←Matrix.mul_assoc U,hu,Matrix.one_mul]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,←he]
  simp only [A,Matrix.mul_assoc]

theorem spectral_rows (V : K → D → ℂ) (w : K → ℝ) :
    ∃ (W : K → D → ℂ) (l : D → ℝ), gram W = gram V ∧
      (∀ d, ∑ i, w i * ‖W i d‖^2 = l d) ∧
      ∀ i, ∑ d, ‖W i d‖^2 * l d = ∑ j, ‖gram V i j‖^2 * w j := by
  let M := Matrix.of (fun d i => V i d)
  obtain ⟨N,l,he,hl⟩ := spectral_rotate M w
  let W := fun i d => N d i
  have e : Nᴴ * N = gram V := he
  refine ⟨W,l,he,fun d => ?_,fun i => ?_⟩
  · have h := congrArg (fun B : Matrix D D ℂ => B d d) hl
    change (N * realDiag w * Nᴴ) d d = realDiag l d d at h
    rw [diag_eval,realDiag,diagonal_apply_eq] at h
    simpa [W,mul_comm] using (Complex.ofReal_injective h)
  have eq : Nᴴ * realDiag l * (Nᴴ)ᴴ = gram V * realDiag w * (gram V)ᴴ := by
    rw [←hl,←e,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h := congrArg (fun B : Matrix K K ℂ => B i i) eq
  rw [diag_eval,diag_eval] at h
  simpa [W,conjTranspose_apply,Complex.star_def] using (Complex.ofReal_injective h)

end Modulus
