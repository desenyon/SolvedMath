module
public import K.Block
@[expose] public section
noncomputable section
namespace Orbit
open Matrix Equiv
open scoped ComplexOrder Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

theorem transport (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (e : K ≃ I) (g : L ≃ J) :
    (P.submatrix e e ⊗ₖ Q.submatrix g g).permanent = (P ⊗ₖ Q).permanent := by
  apply reindex (e.prodCongr g)
  intro i j; rfl

variable {m n : ℕ}

def append (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :=
  (ds P Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem append_psd {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (p : P.PosSemidef) (q : Q.PosSemidef) : (append P Q).PosSemidef :=
  (ds_psd p q).submatrix _

theorem append_per (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    (append P Q).permanent = P.permanent * Q.permanent := by
  rw [←ds_per]
  exact reindex finSumFinEquiv.symm _ _ (fun _ _ => rfl)

theorem append_right (Z : Matrix I I ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    (Z ⊗ₖ append P Q).permanent = (Z ⊗ₖ P).permanent * (Z ⊗ₖ Q).permanent := by
  rw [←kron_ds]
  exact transport Z _ (Equiv.refl _) finSumFinEquiv.symm

theorem append_self (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    (append P Q ⊗ₖ append P Q).permanent =
    (P ⊗ₖ P).permanent * (P ⊗ₖ Q).permanent^2 * (Q ⊗ₖ Q).permanent := by
  rw [append,transport,ds_kron,kron_ds,kron_ds,switch Q P]
  ring

theorem append_twist (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    ((append P Q)ᵀ ⊗ₖ append P Q).permanent =
    (Pᵀ ⊗ₖ P).permanent * (Pᵀ ⊗ₖ Q).permanent^2 * (Qᵀ ⊗ₖ Q).permanent := by
  rw [append,transpose_submatrix,transport,dsT,ds_kron,kron_ds,kron_ds,twist Q P]
  ring

end Orbit
