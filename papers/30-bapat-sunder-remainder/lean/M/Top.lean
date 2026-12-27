module
public import M.Cofactor
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Matrix
open scoped Matrix
variable {K : Type} [Fintype K] [DecidableEq K] {A : Matrix K K ℝ}

def top (h : A.IsHermitian) : ℝ := ⨆ i, h.eigenvalues i

theorem top_bound [Nonempty K] (h : A.IsHermitian) {c : ℝ}
    (g : ∀ t : K → ℝ, t ⬝ᵥ (A *ᵥ t) ≤ c * ∑ i, t i ^ 2) : top h ≤ c := by
  apply ciSup_le
  intro i
  let t := (h.eigenvectorBasis i).ofLp
  have e : ∑ j, t j ^ 2 = 1 := by
    have u := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis i)
    rw [OrthonormalBasis.norm_eq_one,one_pow] at u
    simpa only [t,Real.norm_eq_abs,sq_abs] using u.symm
  have v : h.eigenvalues i = t ⬝ᵥ A *ᵥ t := by
    rw [h.eigenvalues_eq,star_trivial]; rfl
  rw [v]
  simpa only [e,mul_one] using g t

theorem top_psd (h : A.IsHermitian) : (top h • (1 : Matrix K K ℝ) - A).PosSemidef := by
  let U : Matrix K K ℝ := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have v : A = U * diagonal h.eigenvalues * Uᴴ := h.spectral_theorem
  have p : (diagonal (fun _ : K => top h) - diagonal h.eigenvalues).PosSemidef := by
    rw [diagonal_sub,posSemidef_diagonal_iff]
    exact fun i => sub_nonneg.mpr (le_ciSup (Set.finite_range _).bddAbove i)
  have e := p.mul_mul_conjTranspose_same U
  have w : diagonal (fun _ : K => top h) = top h • (1 : Matrix K K ℝ) := by
    rw [←diagonal_one,←diagonal_smul]
    congr 1
    funext i
    simp
  rw [Matrix.mul_sub,Matrix.sub_mul,←v,w,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hu] at e
  exact e

theorem top_form (h : A.IsHermitian) (t : K → ℝ) :
    t ⬝ᵥ (A *ᵥ t) ≤ top h * ∑ i, t i ^2 := by
  have e := (top_psd h).dotProduct_mulVec_nonneg t
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] at e
  simpa only [dotProduct,sq] using e

theorem real_factor (h : A.PosSemidef) :
    ∃ U : Matrix K K ℝ, A = Uᴴ * U := by
  let M : Matrix K K ℝ := h.1.eigenvectorUnitary
  let b := fun i => Real.sqrt (h.1.eigenvalues i)
  have e : diagonal b * diagonal b = diagonal h.1.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (h.eigenvalues_nonneg _)
  refine ⟨diagonal b * Mᴴ,?_⟩
  rw [conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose]
  rw [star_trivial,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal b),e,←Matrix.mul_assoc]
  exact h.1.spectral_theorem

end Remainder
