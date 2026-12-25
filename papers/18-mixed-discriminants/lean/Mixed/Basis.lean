module
public import Mixed.Disc

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Finset Function

variable {I : Type*} [Fintype I] [DecidableEq I]

def Orth (U : Sq I) := Uᵀ * U = 1
def rep (U : Sq I) (a : I → ℝ) := U * diagonal a * Uᵀ
def proj (v : I → ℝ) := vecMulVec v v

namespace Orth
variable {U V : Sq I}

theorem rev (h : Orth U) : U * Uᵀ = 1 := mul_eq_one_comm.mp h

theorem tr (h : Orth U) : Orth Uᵀ := by rw [Orth,transpose_transpose,h.rev]

theorem times (h : Orth U) (k : Orth V) : Orth (U * V) := by
  unfold Orth at *
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,h,one_mul,k]

theorem col_dot (h : Orth U) (i j : I) :
    U.col i ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  change (Uᵀ * U) i j = _
  rw [show Uᵀ * U = 1 from h,one_apply]

theorem weight (h : Orth U) (i : I) : (∑ j, U i j ^ 2) = 1 := by
  simpa [Matrix.mul_apply,sq] using congrArg (fun M : Sq I => M i i) h.rev

theorem rebase (h : Orth U) (k i : I) : ∃ V : Sq I, Orth V ∧ V.col i = U.col k := by
  let V : Sq I := U.submatrix id (Equiv.swap i k)
  refine ⟨V,?_,?_⟩
  · unfold Orth
    ext x y
    change U.col (Equiv.swap i k x) ⬝ᵥ U.col (Equiv.swap i k y) = _
    simp [h.col_dot,one_apply]
  · ext j
    simp [V]

end Orth

theorem rep_sum (U : Sq I) (a : I → ℝ) :
    rep U a = ∑ k, a k • proj (U.col k) := by
  ext i j
  rw [rep,Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_diagonal,proj,vecMulVec_apply]
  ring

theorem rep_symm (U : Sq I) (a : I → ℝ) : (rep U a)ᵀ = rep U a := by
  simp [rep,Matrix.mul_assoc]

theorem rep_congr (U V : Sq I) (a : I → ℝ) :
    Vᵀ * rep U a * V = rep (Vᵀ * U) a := by
  simp [rep,Matrix.mul_assoc]

theorem proj_congr (U : Sq I) (i : I) :
    U * basic i * Uᵀ = proj (U.col i) := by
  ext j k
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · simp [basic,proj,vecMulVec_apply,mul_single_apply_same]
  · intro b _ hb
    rw [basic,mul_single_apply_of_ne _ _ _ _ _ hb,zero_mul]
  · simp

theorem slot_change (A : I → Sq I) (i : I) (M U : Sq I) (h : Orth U) :
    slot (fun j => Uᵀ * A j * U) i (Uᵀ * M * U) = slot A i M := by
  rw [slot_eq,slot_eq,← disc_congr (update A i M) U h]
  congr 1
  funext j
  by_cases e : j = i
  · simp [e]
  · simp [update_of_ne e]

theorem slot_proj (A : I → Sq I) (i : I) {U : Sq I} (h : Orth U) :
    slot A i (proj (U.col i)) =
    disc (fun j : Gone i => chop i (Uᵀ * A j * U)) := by
  rw [basic_disc (fun j => Uᵀ * A j * U) i,← slot_change A i _ U h,← proj_congr]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Uᵀ * U = 1 from h,one_mul,
    Matrix.mul_assoc,show Uᵀ * U = 1 from h,mul_one]

theorem slot_basic_sum (A : I → Sq I) (k : I) :
    ∑ i, slot A i (A i * basic k) = disc A := by
  simp only [slot_eq,disc_update]
  simp only [disc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (τ.symm k)]
  · rw [basic,τ.apply_symm_apply,mul_single_apply_same,mul_one,
      ← Finset.mul_prod_erase _ _ (mem_univ (τ.symm k)),τ.apply_symm_apply]
    ring
  · intro i _ hi
    have hne : τ i ≠ k := fun e => hi (τ.eq_symm_apply.mpr e)
    rw [basic,mul_single_apply_of_ne _ _ _ _ _ hne,mul_zero]
  · simp

theorem slot_frame (A : I → Sq I) {U : Sq I} (h : Orth U) (k : I) :
    ∑ i, slot A i (A i * proj (U.col k)) = disc A := by
  rw [← disc_congr A U h,← slot_basic_sum _ k]
  apply Finset.sum_congr rfl
  intro i _
  rw [← slot_change A i _ U h,← proj_congr]
  simp only [Matrix.mul_assoc,show Uᵀ * U = 1 from h,mul_one]

end Mixed
