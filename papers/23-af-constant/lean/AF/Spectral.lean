module
public import AF.Basis
public import AF.Scalar

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Complex
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A U : Sq I}

def herm (U : Sq I) (a : I → ℝ) := rep U (fun i => a i)
def tr (A : Sq I) := A.trace.re
def purity (A : Sq I) := tr (Aᴴ * A)

theorem spectral (h : A.PosSemidef) : ∃ (U : Sq I) (a : I → ℝ), Orth U ∧
    (∀ i, 0 ≤ a i) ∧ A = herm U a := by
  let U : Sq I := h.isHermitian.eigenvectorUnitary
  have he : Orth U := by
    have hv : U ∈ Matrix.unitaryGroup I ℂ := h.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  refine ⟨U,h.isHermitian.eigenvalues,he,h.eigenvalues_nonneg,?_⟩
  simpa [herm,rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.isHermitian.spectral_theorem

theorem herm_diag (hu : Orth U) (a : I → ℝ) :
    Uᴴ * herm U a * U = diagonal (fun i => (a i:ℂ)) := by
  rw [herm,rep_congr,show Uᴴ * U = 1 from hu,rep,one_mul,conjTranspose_one,mul_one]

theorem tr_congr (hu : Orth U) (A : Sq I) : tr (Uᴴ * A * U) = tr A := by
  rw [tr,trace_mul_comm,← Matrix.mul_assoc,hu.rev,one_mul]; rfl

theorem purity_congr (hu : Orth U) (A : Sq I) : purity (Uᴴ * A * U) = purity A := by
  rw [purity,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ U Uᴴ,hu.rev,mul_one,Matrix.mul_assoc Uᴴ Aᴴ A,tr_congr hu]; rfl

theorem herm_trace (hu : Orth U) (a : I → ℝ) : tr (herm U a) = ∑ i, a i := by
  rw [← tr_congr hu,herm_diag hu]
  simp [tr]

theorem herm_purity (hu : Orth U) (a : I → ℝ) : purity (herm U a) = ∑ i, (a i)^2 := by
  rw [← purity_congr hu,herm_diag hu]
  simp [purity,tr,diagonal_mul_diagonal,pow_two]

omit [DecidableEq I] in
theorem tr_sum (A : Sq I) : tr A = ∑ i, (A i i).re := by simp [tr,trace]
omit [DecidableEq I] in
theorem purity_sum (A : Sq I) : purity A = ∑ i, ∑ j, normSq (A j i) := by
  rw [purity,tr_sum]
  simp only [Matrix.mul_apply,conjTranspose_apply,re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm,star_def,mul_conj,ofReal_re]

omit [DecidableEq I] in
theorem tr_scale (A : Sq I) (c : ℝ) : tr ((c:ℂ) • A) = c*tr A := by
  simp [tr,trace_smul]

omit [DecidableEq I] in
theorem purity_scale (A : Sq I) (c : ℝ) : purity ((c:ℂ) • A) = c^2*purity A := by
  simp [purity_sum,Finset.mul_sum,pow_two]

omit [DecidableEq I] in
theorem tr_nonneg (h : A.PosSemidef) : 0 ≤ tr A := by
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem purity_le (h : A.PosSemidef) : purity A ≤ (tr A)^2 := by
  obtain ⟨U,a,hu,ha,rfl⟩ := spectral h
  rw [herm_purity hu,herm_trace hu,pow_two,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => ha j) (mem_univ i)) (ha i)
