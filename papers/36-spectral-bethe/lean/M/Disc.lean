module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Bethe
open Equiv Equiv.Perm Matrix Finset Function

abbrev Sq (I : Type*) := Matrix I I ℂ
abbrev Gone {I : Type*} (i : I) := {j : I // j ≠ i}
variable {I : Type*} [Fintype I] [DecidableEq I]

def signC (σ : Perm I) : ℂ := (sign σ : ℤ)
def disc (A : I → Sq I) : ℂ :=
  ∑ τ : Perm I, signC τ * ∑ σ : Perm I, signC σ * ∏ i, A i (σ i) (τ i)

theorem disc_tr (A : I → Sq I) : disc (fun i => (A i)ᵀ) = disc A := by
  simp only [disc,Finset.mul_sum,transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def pick (A : I → Sq I) (τ : Perm I) : Sq I := Matrix.of fun r i => A i r (τ i)

theorem disc_det (A : I → Sq I) :
    disc A = ∑ τ : Perm I, signC τ * (pick A τ).det := by
  simp only [disc,det_apply',pick,of_apply,signC]

theorem disc_left (A : I → Sq I) (M : Sq I) :
    disc (fun i => M * A i) = M.det * disc A := by
  rw [disc_det,disc_det,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have e : pick (fun i => M * A i) τ = M * pick A τ := by
    ext
    simp [pick,Matrix.mul_apply]
  rw [e,det_mul]
  ring

theorem disc_right (A : I → Sq I) (M : Sq I) :
    disc (fun i => A i * M) = M.det * disc A := by
  rw [← disc_tr,← disc_tr A]
  simp only [transpose_mul,disc_left,det_transpose]

theorem disc_congr (A : I → Sq I) (U : Sq I) (hU : Uᴴ * U = 1) :
    disc (fun i => Uᴴ * A i * U) = disc A := by
  rw [disc_right,disc_left,← mul_assoc,mul_comm U.det,← det_mul,hU,det_one,one_mul]

theorem disc_scale (A : I → Sq I) (c : I → ℂ) :
    disc (fun i => c i • A i) = (∏ i, c i) * disc A := by
  simp only [disc,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem disc_update (A : I → Sq I) (i : I) (M : Sq I) :
    disc (update A i M) = ∑ τ : Perm I, ∑ σ : Perm I,
      (signC τ * signC σ * ∏ j ∈ univ.erase i, A j (σ j) (τ j)) * M (σ i) (τ i) := by
  simp only [disc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),update_self]
  have e : (∏ j ∈ univ.erase i, update A i M j (σ j) (τ j)) =
      ∏ j ∈ univ.erase i, A j (σ j) (τ j) := Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [e]
  ring

def slot (A : I → Sq I) (i : I) : Sq I →ₗ[ℂ] ℂ where
  toFun M := disc (update A i M)
  map_add' M N := by
    simp only [disc_update,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [disc_update,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem slot_eq (A : I → Sq I) (i : I) (M : Sq I) :
    slot A i M = disc (update A i M) := rfl

theorem slot_self (A : I → Sq I) (i : I) : slot A i (A i) = disc A := by
  rw [slot_eq,update_eq_self]

def chop (i : I) (M : Sq I) : Sq (Gone i) := M.submatrix Subtype.val Subtype.val

def basic (i : I) : Sq I := Matrix.single i i 1

omit [Fintype I] in
theorem outside_perm {i : I} {σ : Perm I}
    (h : σ ∉ Set.range (fun τ : Perm (Gone i) => ofSubtype τ)) : σ i ≠ i := by
  intro he
  have h₁ : ∀ j, σ j ≠ i ↔ j ≠ i := fun j => by
    conv_lhs => rhs; rw [← he]
    exact not_congr σ.injective.eq_iff
  have h₂ : ∀ j, σ j ≠ j → j ≠ i := fun j hj e => hj (by rw [e,he])
  exact h ⟨_,ofSubtype_subtypePerm h₁ h₂⟩

theorem basic_disc (A : I → Sq I) (i : I) :
    disc (fun j : Gone i => chop i (A j)) = slot A i (basic i) := by
  rw [slot_eq,disc_update,disc]
  apply Fintype.sum_of_injective (fun τ : Perm (Gone i) => ofSubtype τ) ofSubtype_injective
  · intro τ ht
    simp [basic,(outside_perm ht).symm]
  intro τ
  rw [Finset.mul_sum]
  apply Fintype.sum_of_injective (fun σ : Perm (Gone i) => ofSubtype σ) ofSubtype_injective
  · intro σ hs
    simp [basic,(outside_perm hs).symm]
  intro σ
  have ef (π : Perm (Gone i)) : ofSubtype π i = i := by
    exact ofSubtype_apply_of_not_mem π (by simp)
  rw [ef,ef,show basic i i i = 1 by simp [basic],mul_one]
  rw [Finset.prod_subtype (univ.erase i) (p := fun j => j ≠ i) (F := inferInstance) (by simp)]
  simp only [signC,sign_ofSubtype,ofSubtype_apply_coe,chop,submatrix_apply,mul_assoc]

end Bethe
