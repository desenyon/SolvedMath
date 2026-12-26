module
public import QP.Sign
@[expose] public section
noncomputable section
namespace QP
open Matrix Finset
open scoped ComplexOrder
variable {m : ℕ}

abbrev front (i : Fin m) : Fin (m+6) := i.castAdd 6
abbrev back (m : ℕ) (i : Fin 6) := i.natAdd m

theorem apart (i : Fin m) (j : Fin 6) : front i ≠ back m j := by
  intro h
  have hh := congrArg Fin.val h
  change i.val = m + j.val at hh
  omega

def cut (m : ℕ) : Sq (m+6) →ₗ[ℂ] Sq 6 where
  toFun X := X.submatrix (back m) (back m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inc (m : ℕ) : Rect (m+6) 6 := of fun i j => if i = back m j then 1 else 0
def mask (m : ℕ) (i : Fin (m+6)) : ℂ := if i.val < m then 1 else 0

def pad (m : ℕ) : Sq (m+6) →ₗ[ℂ] Sq (m+6) :=
  sand (diagonal (mask m)) + (sand (inc m)).comp (witness.comp (cut m))

theorem pad_pos {X : Sq (m+6)} (h : X.PosSemidef) : (pad m X).PosSemidef :=
  (h.mul_mul_conjTranspose_same _).add
    ((witness_pos (h.submatrix (back m))).mul_mul_conjTranspose_same (inc m))

theorem pad_apply (X : Sq (m+6)) (i j : Fin (m+6)) : pad m X i j =
    mask m i * X i j * star (mask m j) +
    (∑ q, (∑ p, inc m i p * witness (cut m X) p q) * star (inc m j q)) := by
  change (diagonal (mask m) * X * (diagonal (mask m))ᴴ) i j +
    (inc m * witness (cut m X) * (inc m)ᴴ) i j = _
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  rfl

@[simp] theorem mask_front (i : Fin m) : mask m (front i) = 1 := by
  exact ite_eq_left i.isLt
@[simp] theorem mask_back (i : Fin 6) : mask m (back m i) = 0 := by
  exact ite_eq_right (show ¬m+i.val<m by omega)
@[simp] theorem inc_front (i : Fin m) (j : Fin 6) : inc m (front i) j = 0 :=
  ite_eq_right (apart i j)
@[simp] theorem inc_back (i j : Fin 6) : inc m (back m i) j = if i = j then 1 else 0 := by
  simp [inc,back,(Fin.natAdd_injective 6 m).eq_iff]

@[simp] theorem pad_ll (X : Sq (m+6)) (i j : Fin m) :
    pad m X (front i) (front j) = X (front i) (front j) := by simp [pad_apply]
@[simp] theorem pad_lr (X : Sq (m+6)) (i : Fin m) (j : Fin 6) :
    pad m X (front i) (back m j) = 0 := by simp [pad_apply]
@[simp] theorem pad_rl (X : Sq (m+6)) (i : Fin 6) (j : Fin m) :
    pad m X (back m i) (front j) = 0 := by simp [pad_apply]
@[simp] theorem pad_rr (X : Sq (m+6)) (i j : Fin 6) :
    pad m X (back m i) (back m j) = witness (cut m X) i j := by simp [pad_apply]

theorem pad_unital (m : ℕ) : pad m 1 = 1 := by
  have hc : cut m 1 = 1 := by
    ext i j
    change (1 : Sq (m+6)) (back m i) (back m j) = _
    simp [one_apply,back,(Fin.natAdd_injective 6 m).eq_iff]
  ext i j
  refine Fin.addCases (m:=m) ?_ ?_ i <;> intro a <;>
    refine Fin.addCases (m:=m) ?_ ?_ j <;> intro b
  · exact pad_ll _ _ _
  · rw [pad_lr,one_apply,ite_eq_right (apart _ _)]
  · rw [pad_rl,one_apply,ite_eq_right (apart _ _).symm]
  · rw [pad_rr,hc,witness_unital]
    exact congrArg (fun A => A a b) hc.symm

theorem pad_trace (X : Sq (m+6)) : (pad m X).trace = X.trace := by
  simp only [trace,diag_apply,Fin.sum_univ_add (a:=m) (b:=6)]
  simp_rw [pad_ll,pad_rr]
  exact congrArg (_ + ·) (witness_trace (cut m X))

theorem pad_bistochastic (m : ℕ) : bistochastic (pad m) :=
  ⟨fun _ h => pad_pos h,pad_unital m,pad_trace⟩
end QP
