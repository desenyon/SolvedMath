module
public import Mixed.Basis
public import Mathlib.Algebra.Order.Star.Real
public import Mixed.Law

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {A U : Sq I} {a : I → ℝ}
def Contract (A : Sq I) := A.PosSemidef ∧ (1-A).PosSemidef

theorem rep_diag (h : Orth U) (a : I → ℝ) : Uᵀ * rep U a * U = diagonal a := by
  rw [rep_congr,show Uᵀ * U = 1 from h,rep,one_mul,transpose_one,mul_one]

theorem rep_psd (U : Sq I) (ha : ∀ i, 0 ≤ a i) : (rep U a).PosSemidef := by
  simpa [rep] using (Matrix.PosSemidef.diagonal (d := a) ha).mul_mul_conjTranspose_same U

theorem rep_le (h : Orth U) (a : I → ℝ) :
    1 - rep U a = rep U (fun i => 1 - a i) := by
  rw [rep,rep,← diagonal_sub,diagonal_one,mul_sub,sub_mul,mul_one,h.rev]

theorem rep_contract (h : Orth U) (ha : UnitRow a) : Contract (rep U a) := by
  refine ⟨rep_psd _ fun i => (ha i).1,?_⟩
  rw [rep_le h]
  exact rep_psd _ fun i => sub_nonneg.mpr (ha i).2

omit [Fintype I] in
theorem chop_contract (i : I) (h : Contract A) : Contract (chop i A) := by
  refine ⟨h.1.submatrix _,?_⟩
  have e := h.2.submatrix (fun j : Gone i => j.val)
  rw [submatrix_sub] at e
  simp only [Pi.sub_apply,submatrix_one _ Subtype.val_injective] at e
  exact e

theorem rep_nonneg (h : Orth U) (ha : (rep U a).PosSemidef) (i : I) : 0 ≤ a i := by
  have he : (Uᵀ * rep U a * U).PosSemidef := by
    simpa using ha.conjTranspose_mul_mul_same U
  rw [rep_diag h] at he
  simpa using he.diag_nonneg (i := i)

theorem spectral (h : A.PosSemidef) : ∃ (U : Sq I) (a : I → ℝ), Orth U ∧
    (∀ i, 0 ≤ a i) ∧ A = rep U a := by
  let U : Sq I := h.isHermitian.eigenvectorUnitary
  have he : Orth U := by
    have hv : U ∈ Matrix.unitaryGroup I ℝ := h.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  refine ⟨U,h.isHermitian.eigenvalues,he,h.eigenvalues_nonneg,?_⟩
  simpa [rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.isHermitian.spectral_theorem

theorem spectral_unit (h : Contract A) : ∃ (U : Sq I) (a : I → ℝ), Orth U ∧
    UnitRow a ∧ A = rep U a := by
  obtain ⟨U,a,hu,ha,rfl⟩ := spectral h.1
  have hc := h.2
  rw [rep_le hu] at hc
  exact ⟨U,a,hu,fun i => ⟨ha i,sub_nonneg.mp (rep_nonneg hu hc i)⟩,rfl⟩

end Mixed
