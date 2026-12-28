module
public import C.Star
public import Mathlib.Data.ZMod.Defs

@[expose] public section
noncomputable section
namespace LongCycles
open Matrix Finset Real
open scoped Fin.CommRing

variable {p : ℕ} [NeZero p]

def jump (p : ℕ) [NeZero p] := ((p/2 : ℕ) : Fin p)

def web (P : Mat (Index p)) :=
  P B D * (P B B * P D D)^(p/2) * (∏ i, P (A i) (A (i+jump p))) /
    ∏ i, (P (A i) B * P (A i) D)

theorem invert_jump (ho : Odd p) : (-2:Fin p) * jump p = 1 := by
  have he : 2 * (p/2) + 1 = p := by obtain ⟨k,hk⟩ := ho; omega
  have hh := congrArg (fun x : ℕ => (x : Fin p)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Fin.natCast_self] at hh
  unfold jump
  rw [neg_mul,neg_eq_iff_add_eq_zero]
  exact hh

def ordering (ho : Odd p) : Fin p ≃ Fin p where
  toFun i := jump p * i
  invFun i := -2 * i
  left_inv i := by dsimp; rw [← mul_assoc,invert_jump ho,one_mul]
  right_inv i := by dsimp; rw [← mul_assoc,mul_comm (jump p),invert_jump ho,one_mul]

def extendOrder (ho : Odd p) : Index p ≃ Index p :=
  Equiv.sumCongr (ordering ho) (Equiv.refl Bool)

theorem rotate (ho : Odd p) (P : Mat (Index p)) :
    ratio (P.submatrix (extendOrder ho) (extendOrder ho)) = web P := by
  let f := ordering ho
  have h (i : Fin p) : f (i+1) = f i + jump p := by simp [f,ordering,mul_add]
  have h1 := f.prod_comp (fun i => P (A i) (A (i+jump p)))
  have h2 := f.prod_comp (fun i => P (A i) B * P (A i) D)
  change P B D * (P B B*P D D)^(p/2) * (∏ i, P (A (f i)) (A (f (i+1)))) /
    (∏ i, (P (A (f i)) B * P (A (f i)) D)) = _
  simp_rw [h]
  rw [h1,h2]; rfl

theorem web_lub (hp : 7 ≤ p) (ho : Odd p) :
    IsLUB {r | ∃ P : Mat (Index p), Lorentz P ∧ web P = r} ((1+cos (π/p))^p) := by
  suffices {r | ∃ P : Mat (Index p), Lorentz P ∧ web P = r} =
      {r | ∃ P : Mat (Index p), Lorentz P ∧ ratio P = r} by
    rw [this]; exact cycle_lub hp ho
  ext r
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact ⟨_,hP.pull (extendOrder ho),rotate ho P⟩
  · rintro ⟨P,hP,rfl⟩
    refine ⟨_,hP.pull (extendOrder ho).symm,?_⟩
    rw [← rotate ho]
    congr 1
    ext i j
    simp
