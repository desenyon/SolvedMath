module
public import Z.Core

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset
variable {m k : ℕ}

abbrev Singles (m : ℕ) := Fin (m-1)
abbrev Extras (m k : ℕ) := Fin k × Fin (2*m)
abbrev Tail (m k : ℕ) := Singles m ⊕ Extras m k
abbrev Low (m k : ℕ) := Fin m ⊕ Tail m k
abbrev Idx (m k : ℕ) := Fin m ⊕ Low m k

def phase (i : Fin m) (b : ℕ) : ℚ :=
  if b ≤ i.val ∨ m+i.val < b then 1 else -1

def column : Idx m k → ℕ
  | .inl j => j.val
  | .inr (.inl j) => j.val+m
  | .inr (.inr (.inl j)) => j.val+1
  | .inr (.inr (.inr j)) => j.2.val

def baseCol : Idx m k → Low m k
  | .inl j => .inl j
  | .inr j => j

def frame (C : Mat (Low m k)) : Mat (Idx m k) :=
  Matrix.of fun i j => Sum.elim (fun a => phase a (column j)) (fun a => C a (baseCol j)) i

theorem sign_frame {C : Mat (Low m k)} (h : Sign C) : Sign (frame C) := by
  intro i j
  cases i with
  | inl i => simp only [frame,of_apply,Sum.elim_inl,phase]; split <;> simp
  | inr i => exact h i (baseCol j)

def stair (m : ℕ) : Mat (Fin m) := Matrix.of fun i j => phase i j.val

theorem step_stair (i j : Fin m) (h : j.val+1=i.val) (x : Fin m → ℚ) :
    (stair m *ᵥ x) i - (stair m *ᵥ x) j = 2*x i := by
  simp only [mulVec,dotProduct,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [stair, of_apply,phase]
    split_ifs <;> first | omega | ring
  · intro u _ hu
    have hn : u.val ≠ i.val := by omega
    simp only [stair,of_apply,phase]
    split_ifs <;> first | omega | ring

theorem stair_unit (m : ℕ) : IsUnit (stair m) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  have h (i : Fin m) (hi : 0 < i.val) : x i=y i := by
    let j : Fin m := ⟨i.val-1,by omega⟩
    have he : j.val+1=i.val := by simp [j]; omega
    have hd := step_stair i j he x
    rw [e,step_stair i j he y] at hd
    linarith
  ext i
  by_cases hi : 0 < i.val
  · exact h _ hi
  have g := congrFun e i
  simp only [mulVec,dotProduct] at g
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => stair m i j * y j)
    (mem_univ i)] at g
  have hs : ∑ j ∈ univ.erase i, stair m i j * x j =
      ∑ j ∈ univ.erase i, stair m i j * y j := by
    refine sum_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    rw [h j (by omega)]
  rw [hs, add_left_inj] at g
  simpa [stair,phase] using g

theorem frame_rank (C : Mat (Low m k)) : (frame C).rank = m + C.rank := by
  let R : Matrix (Fin m) (Low m k) ℚ := Matrix.of fun i j => phase i (column (.inr j))
  let N : Matrix (Low m k) (Fin m) ℚ := (1 : Mat (Low m k)).submatrix
    (Equiv.refl _) Sum.inl
  let W := fromBlocks (stair m) R N 1
  have hn : R * N = -stair m := by
    unfold N
    rw [mul_submatrix_one]
    ext i j
    change phase i (j.val+m) = -phase i j.val
    unfold phase
    split_ifs <;> first | omega | norm_num
  have hu : IsUnit W := by
    rw [isUnit_iff_isUnit_det,show W = _ from rfl,det_fromBlocks_one₂₂,hn,sub_neg_eq_add,
      ← two_smul ℚ,det_smul]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).pow _ |>.mul
      ((isUnit_iff_isUnit_det _).mp (stair_unit m))
  let D : Mat (Idx m k) := fromBlocks 1 0 0 C
  have hf : frame C = D * W := by
    rw [show D = _ from rfl, show W = _ from rfl, fromBlocks_multiply, Matrix.one_mul, Matrix.one_mul,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_one,
      add_zero,add_zero,zero_add,zero_add]
    unfold N
    rw [mul_submatrix_one]
    ext i j
    cases i <;> cases j <;> rfl
  have hr : D.rank = m + C.rank := by rw [show D = _ from rfl,separated,rank_one,Fintype.card_fin]
  rw [hf,← hr]
  have hh := rank_mul_ge D W
  rw [rank_of_isUnit W hu] at hh
  exact le_antisymm (rank_mul_le_left D W) (Nat.le_of_add_le_add_right hh)
