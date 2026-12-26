module
public import AF.Disc

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Function

variable {I : Type*} [Fintype I] [DecidableEq I]

def Orth (U : Sq I) := Uᴴ * U = 1
def rep (U : Sq I) (a : I → ℂ) := U * diagonal a * Uᴴ
def proj (v : I → ℂ) := vecMulVec v (star v)

namespace Orth
variable {U V : Sq I}

theorem rev (h : Orth U) : U * Uᴴ = 1 := mul_eq_one_comm.mp h

theorem tr (h : Orth U) : Orth Uᴴ := by rw [Orth,conjTranspose_conjTranspose,h.rev]

theorem times (h : Orth U) (k : Orth V) : Orth (U * V) := by
  unfold Orth at *
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h,one_mul,k]

theorem col_dot (h : Orth U) (i j : I) :
    star (U.col i) ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  change (Uᴴ * U) i j = _
  rw [show Uᴴ * U = 1 from h,one_apply]

theorem rebase (h : Orth U) (k i : I) : ∃ V : Sq I, Orth V ∧ V.col i = U.col k := by
  let V : Sq I := U.submatrix id (Equiv.swap i k)
  refine ⟨V,?_,?_⟩
  · unfold Orth
    ext x y
    change star (U.col (Equiv.swap i k x)) ⬝ᵥ U.col (Equiv.swap i k y) = _
    simp [h.col_dot,one_apply]
  · ext j
    simp [V]

end Orth

theorem rep_sum (U : Sq I) (a : I → ℂ) :
    rep U a = ∑ k, a k • proj (U.col k) := by
  ext i j
  rw [rep,Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.mul_diagonal,proj,vecMulVec_apply]
  ring

theorem rep_congr (U V : Sq I) (a : I → ℂ) :
    Vᴴ * rep U a * V = rep (Vᴴ * U) a := by
  simp [rep,Matrix.mul_assoc]

theorem proj_congr (U : Sq I) (i : I) :
    U * basic i * Uᴴ = proj (U.col i) := by
  ext j k
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · simp [basic,proj,vecMulVec_apply,mul_single_apply_same]
  · intro b _ hb
    rw [basic,mul_single_apply_of_ne _ _ _ _ _ hb,zero_mul]
  · simp

theorem slot_change (A : I → Sq I) (i : I) (M U : Sq I) (h : Orth U) :
    slot (fun j => Uᴴ * A j * U) i (Uᴴ * M * U) = slot A i M := by
  rw [slot_eq,slot_eq,← disc_congr (update A i M) U h]
  congr 1
  funext j
  by_cases e : j = i
  · simp [e]
  · simp [update_of_ne e]

theorem slot_proj (A : I → Sq I) (i : I) {U : Sq I} (h : Orth U) :
    slot A i (proj (U.col i)) =
    disc (fun j : Gone i => chop i (Uᴴ * A j * U)) := by
  rw [basic_disc (fun j => Uᴴ * A j * U) i,← slot_change A i _ U h,← proj_congr]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Uᴴ * U = 1 from h,one_mul,
    Matrix.mul_assoc,show Uᴴ * U = 1 from h,mul_one]

end AF
