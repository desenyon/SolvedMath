module
public import M.Error

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
open scoped ComplexConjugate

variable {n l : ℕ}

def allW (n l : ℕ) := project id (word (array n l))

def branch (n l : ℕ) (d : D) (x : State n l) :=
  if n-tri l ≤ count x d then allW n l x else 0

theorem swap_row (z : ℂ) (t : ℝ) (d : D) :
    row z t (swap (0:D) 1 d) = conj (row z t d) := by
  fin_cases d <;> simp [swap_apply_def,row]

theorem swap_full (x : State n l) :
    allW n l (swap (0:D) 1 ∘ x) = conj (allW n l x) := by
  simp only [allW,project,word,array,Function.comp_apply,id_eq,swap_row,map_sum,map_prod]

theorem branches_eq (n l : ℕ) : size (branch n l 0)^2 = size (branch n l 1)^2 := by
  rw [size_sq,size_sq]
  apply Fintype.sum_equiv (arrowCongr (Equiv.refl _) (swap (0:D) 1))
  intro x
  change ‖branch n l 0 x‖^2 = ‖branch n l 1 (swap (0:D) 1 ∘ x)‖^2
  have e : count (swap (0:D) 1 ∘ x) 1 = count x 0 := by
    simp only [count,Function.comp_apply,swap_apply_eq_iff,swap_apply_right]
  rw [branch,branch,e,swap_full]
  split <;> simp

theorem branches_split (h : Scale n l) :
    size (allW n l)^2 = 2 * size (branch n l 0)^2 := by
  rw [two_mul, branches_eq n l]
  nth_rw 1 [←branches_eq n l]
  rw [size_sq,size_sq,size_sq,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold branch
  by_cases h1 : n-tri l ≤ count x 1
  · simp [h1,disjoint h x h1]
  by_cases h0 : n-tri l ≤ count x 0
  · simp [h1,h0]
  · simp [h1,h0,allW,full_support h x h0 h1]

theorem anchor_size (h : Scale n l) : fac n ≤ size (branch n l 0) := by
  let x : State n l := fun _ => 0
  have c : count x 0 = n := by simp [x,count_const,card_array h]
  have u : ‖word (array n l) x‖ = 1 := by
    simp only [word,norm_prod,x,array,row,↓reduceIte,Complex.norm_conj,phase_unit,prod_const_one]
  have e : ‖branch n l 0 x‖ = fac n := by
    rw [branch,ite_eq_left (by rw [c]; omega)]
    have g (σ : Perm (Idx n l)) : x ∘ σ = x := rfl
    simp only [allW,project,id_eq,g,sum_const,card_univ,Fintype.card_perm,card_array h,
      nsmul_eq_mul,norm_mul,Complex.norm_natCast,u,mul_one,fac]
  apply square_root_le (size_nn _)
  rw [size_sq,←e]
  exact single_le_sum (fun y _ => sq_nonneg ‖branch n l 0 y‖) (mem_univ x)

theorem branch_factor (h : Scale n l) :
    fac n * (gram (array n l)).permanent.re = 2 * size (branch n l 0)^2 := by
  have e := branches_split h
  rw [allW,full_sq,card_array h,←gram_sum] at e
  exact e

end Remainder
