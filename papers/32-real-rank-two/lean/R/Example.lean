module
public import R.Matrix
@[expose] public section
noncomputable section
namespace Plane
open Finset Matrix Polynomial Real
abbrev Idx (r : ℕ) := Bool ⊕ Fin r

def level (r : ℕ) := √(sharp*((r:ℝ)+1))

theorem level_sq (r : ℕ) : level r ^ 2 = sharp*((r:ℝ)+1) :=
  Real.sq_sqrt (mul_nonneg sharp_pos.le (by positivity))

def ax (r : ℕ) : Option (Idx r) → ℝ
  | none => 1
  | some (.inl false) => level r
  | some (.inl true) => -level r
  | some (.inr _) => 0

def byR (r : ℕ) : Option (Idx r) → ℝ
  | none => 0
  | some _ => 1

def exampleA (r : ℕ) := gram2 (ax r) (byR r)
def px (r : ℕ) := ax r ∘ some
def py (r : ℕ) := byR r ∘ some
def xs (r : ℕ) := seqP (px r) (py r) univ

theorem size_idx (r : ℕ) : Fintype.card (Idx r) = r+2 := by
  simp [Idx,add_comm]

theorem example_diag (r : ℕ) (i : Option (Idx r)) : 0 < exampleA r i i := by
  cases i with
  | none => norm_num [exampleA,ax,byR,gram2]
  | some i =>
    simp only [exampleA,gram2,of_apply,byR,one_mul]
    linarith [sq_nonneg (ax r (some i))]

theorem example_psd (r : ℕ) : (exampleA r).PosSemidef := (gram_rank _ _).1

theorem example_rank (r : ℕ) : (exampleA r).rank = 2 := by
  let z : Fin 2 → Option (Idx r) := ![none,some (.inl false)]
  let B := (exampleA r).submatrix z z
  have h : B.det = 1 := by
    rw [det_fin_two]
    simp [B,z,exampleA,gram2,ax,byR]
  have e := rank_of_det_ne_zero (show B.det ≠ 0 by rw [h]; norm_num)
  rw [Fintype.card_fin] at e
  exact le_antisymm (gram_rank _ _).2 (e.symm.le.trans (rank_submatrix_le _ z z))

theorem product_example (r : ℕ) :
    prodLin (px r) (py r) univ = 1 - C (level r^2)*X^2 := by
  rw [prodLin,Fintype.prod_sum_type,Fintype.prod_bool]
  simp [px,py,ax,byR,lin]
  ring

theorem xs_eq (r k : ℕ) : xs r k =
    (if k = 0 then 1 else 0) - (if k = 2 then level r^2 else 0) := by
  rw [xs,seqP,product_example,coeff_sub,coeff_one,coeff_C_mul_X_pow]

theorem vanish_example (r k : ℕ) (h : 3 ≤ k) : denLine (px r) (py r) univ k = 0 := by
  have : xs r k = 0 := by simp [xs_eq,show k ≠ 0 by omega,show k ≠ 2 by omega]
  unfold xs at this
  rw [denLine,this]; ring

theorem example_per (r : ℕ) :
    (exampleA r).permanent = fac (r+2) + 6*fac r*(level r^2)^2 := by
  rw [exampleA,full_per (n:=r+3) _ _ rfl (by rw [size_idx]; omega)]
  simp only [ax,one_pow,one_mul,card_univ,size_idx]
  change (∑ k ∈ range (r+3), fac (r+2-k)*denLine (px r) (py r) univ k) = _
  rw [←sum_subset (range_mono (by omega : 3 ≤ r+3)) (by
    intro k _ hk
    rw [mem_range] at hk
    rw [vanish_example _ _ (by omega),mul_zero])]
  change (∑ k ∈ range 3, fac (r+2-k)*(fac (k+1)*xs r k^2)) = _
  norm_num [sum_range_succ,xs_eq,fac_succ,fac_zero]
  ring

theorem gone (r k : ℕ) (h : 3 ≤ k) : seqP (px r) (py r) univ k = 0 := by
  change xs r k = _
  simp [xs_eq,show k ≠ 0 by omega,show k ≠ 2 by omega]

theorem vanished_num (r k : ℕ) (h : 3 ≤ k) : numLine (px r) (py r) univ k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [numLine,ite_eq_right (by omega),Nat.add_sub_cancel,deleted_diag,gone r _ h]
    have e : ∀ i ∈ range (k+1), seqP (px r) (py r) univ (2*(k+1)-i) = 0 :=
      fun i hi => gone _ _ (by rw [mem_range] at hi; omega)
    rw [sum_eq_zero (fun i hi => by rw [e i hi,mul_zero])]
    ring

theorem first_num (r : ℕ) :
    numLine (px r) (py r) univ 1 = 2*level r^2 ∧
    numLine (px r) (py r) univ 2 = 2*(level r^2)^2 := by
  have eq (k : ℕ) : seqP (px r) (py r) univ k = xs r k := rfl
  norm_num [numLine,deleted_diag,eq,xs_eq,sum_range_succ,fac,Nat.factorial]

theorem example_sel (r : ℕ) :
    selected (exampleA r) = 2*fac (r+1)*level r^2 + 2*fac r*(level r^2)^2 := by
  rw [exampleA,selected_per (n:=r+3) _ _ rfl (by rw [size_idx]; omega)]
  simp only [ax,one_pow,one_mul,card_univ,size_idx]
  change (∑ k ∈ range (r+3), fac (r+2-k)*numLine (px r) (py r) univ k) = _
  rw [←sum_subset (range_mono (by omega : 3 ≤ r+3)) (by
    intro k _ hk
    rw [mem_range] at hk
    rw [vanished_num _ _ (by omega),mul_zero])]
  have z : numLine (px r) (py r) univ 0 = 0 := by simp [numLine]
  norm_num [sum_range_succ,z,(first_num r).1,(first_num r).2]
  ring
end Plane
