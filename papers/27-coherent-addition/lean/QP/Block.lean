module
public import QP.Positive

@[expose] public section
noncomputable section
namespace QP
open Matrix Finset
open scoped ComplexOrder
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
abbrev Z (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
variable {m n p : ℕ}

def cm (A : Z m n) : Rect m n := A.map (Int.castRingHom ℂ)
@[simp] theorem cm_entry (A : Z m n) (i : Fin m) (j : Fin n) :
    cm A i j = (A i j : ℂ) := rfl

theorem cm_mul (A : Z m n) (B : Z n p) : cm (A * B) = cm A * cm B := by
  unfold cm
  rw [Matrix.map_mul]

theorem cm_star (A : Z m n) : (cm A)ᴴ = cm Aᵀ := by
  ext; simp

theorem cm_real (A : Z m n) : ((cm A)ᴴ)ᵀ = cm A := by
  ext; simp

theorem cm_J {J : Z n n} (h : Jᵀ = -J ∧ Jᵀ * J = 1) : structureJ (cm J) := by
  constructor
  · change cm Jᵀ = -cm J
    rw [h.1]; ext; simp
  · rw [cm_star,←cm_mul,h.2]
    ext; simp [one_apply]

def sand (A : Rect m n) : Sq n →ₗ[ℂ] Sq m where
  toFun X := A * X * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp

def flipped (A : Rect m n) : Sq n →ₗ[ℂ] Sq m where
  toFun X := A * Xᵀ * Aᴴ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp

theorem sand_single (M : Rect m n) (a b : Fin n) (i j : Fin m) :
    (M * single a b (1:ℂ) * Mᴴ) i j = M i a * star (M j b) := by
  rw [Matrix.mul_apply, sum_eq_single b]
  · simp
  · intro x _ hx
    rw [mul_single_apply_of_ne _ _ _ _ _ hx,zero_mul]
  · simp

def block (P : Z n m) (J : Z m m) (S : Z m n) : Sq n →ₗ[ℂ] Sq n :=
  (sand (cm P)).comp ((bh (cm J)).comp (sand (cm S)))

theorem block_psd (P : Z n m) {J : Z m m} (S : Z m n)
    (h : Jᵀ = -J ∧ Jᵀ * J = 1) {A : Sq n} (ha : A.PosSemidef) :
    (block P J S A).PosSemidef :=
  (bh_positive (cm_J h) (ha.mul_mul_conjTranspose_same (cm S))).mul_mul_conjTranspose_same (cm P)

theorem block_exp (P : Z n m) (J : Z m m) (S : Z m n) (A : Sq n) :
    block P J S A =
      (cm S * A * (cm S)ᴴ).trace • cm (P * Pᵀ) -
      cm (P * S) * A * (cm (P * S))ᴴ -
      cm (P * J * S) * Aᵀ * (cm (P * J * S))ᴴ := by
  change cm P * (_ - _ - _) * (cm P)ᴴ = _
  rw [show sand (cm S) A = cm S * A * (cm S)ᴴ from rfl]
  simp only [cm_mul,← cm_star,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,transpose_mul,cm_real,conjTranspose_mul,Matrix.mul_assoc]
  have e : (cm S)ᵀ = (cm S)ᴴ := by ext; simp
  rw [e]

def blockZ (P : Z n m) (J : Z m m) (S : Z m n) : Tensor ℤ n :=
  fun a b i j =>
    (∑ k, S k a * S k b) * (P * Pᵀ) i j -
    (P * S) i a * (P * S) j b - (P * J * S) i b * (P * J * S) j a

theorem block_entry (P : Z n m) (J : Z m m) (S : Z m n) (a b i j : Fin n) :
    coeff (block P J S) a b i j = (blockZ P J S a b i j : ℂ) := by
  rw [coeff,block_exp]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,diag_apply,
    transpose_single,sand_single,cm_entry,blockZ]
  simp
end QP
