module
public import M.Hit
public import M.Gap
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Real

variable {n : ℕ}

def order (f : Fin n → ℝ) := Tuple.sort (fun i => -f i)

def sorted (f : Fin n → ℝ) (j : ℕ) := if h : j < n then f (order f ⟨j,h⟩) else 0

def first (f : Fin n → ℝ) (k : ℕ) := univ.filter fun i => ((order f).symm i).val < k

def delta (f : Fin n → ℝ) (j : ℕ) := sorted f j - sorted f (j+1)

theorem first_le (f : Fin n → ℝ) (k : ℕ) : (first f k).card ≤ k := by
  let g := fun i : ↥(first f k) =>
    (⟨((order f).symm i.val).val,(mem_filter.mp i.property).2⟩ : Fin k)
  have hg : Function.Injective g := by
    intro i j h
    exact Subtype.ext ((order f).symm.injective (Fin.ext (congrArg (@Fin.val k) h)))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ hg

theorem increase {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (j : ℕ) (hj : j < n) :
    0 ≤ delta f j := by
  rw [delta,sorted,sorted,dite_eq_left hj,sub_nonneg]
  split
  next h =>
    have g := Tuple.monotone_sort (fun i => -f i)
      (show (⟨j,hj⟩ : Fin n) ≤ ⟨j+1,h⟩ from Nat.le_succ _)
    exact neg_le_neg_iff.mp g
  exact hf _

theorem sorted_last (f : Fin n → ℝ) : sorted f n = 0 :=
  dite_eq_right (lt_irrefl _)

theorem sorted_sq (f : Fin n → ℝ) :
    ∑ j ∈ range n, sorted f j ^2 = ∑ i, f i ^2 := by
  rw [←Fin.sum_univ_eq_sum_range (fun j => sorted f j ^ 2)]
  refine Fintype.sum_equiv (order f) _ _ fun i => ?_
  rw [sorted,dite_eq_left i.isLt]

theorem split_real (f : Fin n → ℝ) (i : Fin n) :
    (f i:ℂ) = ∑ j ∈ range n, (delta f j:ℂ) * ind (first f (j+1)) i := by
  let m := ((order f).symm i).val
  have a : m < n := Fin.isLt _
  have e (j : ℕ) : i ∈ first f (j+1) ↔ m ≤ j := by
    simp only [first,mem_filter,mem_univ,true_and,Nat.lt_succ_iff,m]
  have u : (range n).filter (fun j => m ≤ j) = Ico m n := by
    ext j
    simp [and_comm]
  simp only [ind,e,mul_ite,mul_one,mul_zero]
  rw [←sum_filter,u,←Complex.ofReal_sum]
  congr 1
  have v := sum_Ico_sub (sorted f) a.le
  rw [sorted_last,zero_sub] at v
  have z : sorted f m = f i := by rw [sorted,dite_eq_left a]; exact congrArg f ((order f).apply_symm_apply i)
  rw [←neg_inj,←sum_neg_distrib]
  simp only [delta,neg_sub,v,z]

theorem split_mark {B : Type} (V : Fin n → B → ℂ) (f : Fin n → ℝ) :
    mark V (fun i => (f i:ℂ)) =
      ∑ j ∈ range n, (delta f j:ℂ) • mark V (ind (first f (j+1))) := by
  funext p
  simp only [mark,flag,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  conv_lhs =>
    arg 2
    ext σ
    rw [split_real f (σ.symm p.1),sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

end Remainder
