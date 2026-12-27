module
public import M.Discount

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
open scoped ComplexConjugate

variable [Start] {n l : ℕ}

def allW (n l : ℕ) := project id (weighted (array n l))

def branch (n l : ℕ) (d : D) (x : State n l) :=
  if n-tri l ≤ count x d then allW n l x else 0

theorem weighted_out (x : State n l) :
    allW n l x = (weight x:ℂ) * project id (word (array n l)) x := by
  simp only [allW,project,id_eq,weighted,weight,count_comp,mul_sum]

omit [Start] in
theorem swap_row (z : ℂ) (t : ℝ) (d : D) :
    row z t (swap (0:D) 1 d) = conj (row z t d) := by
  fin_cases d <;> simp [swap_apply_def,row]

theorem swap_full (x : State n l) :
    allW n l (swap (0:D) 1 ∘ x) = conj (allW n l x) := by
  have e : weight (swap (0:D) 1 ∘ x) = weight x := by
    simp only [weight,count,Function.comp_apply,swap_apply_eq_iff,
      show swap (0:D) 1 2 = 2 by decide]
  rw [weighted_out,weighted_out,e,map_mul,Complex.conj_ofReal]
  simp only [project,word,array,Function.comp_apply,id_eq,swap_row,map_sum,map_prod]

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
  · simp [h1,h0,weighted_out,full_support h x h0 h1]

theorem branch_le (h : Scale n l) :
    size (branch n l 0)^2 ≤ (fac n * (1+discount*reserve))^2 := by
  apply le_trans _ (pow_le_pow_left₀ (size_nn _) (piece_bound h) 2)
  rw [size_sq,size_sq]
  apply sum_le_sum
  intro y _
  unfold branch allW
  split
  next a => rw [piece_support h y a]
  next => rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

omit [Start] in
theorem fac_pos (n : ℕ) : 0 < fac n := by unfold fac; positivity

theorem denominator (h : Scale n l) :
    (gram (augment (array n l))).permanent.re ≤ 2 * fac n * (1+discount*reserve)^2 := by
  have e := branches_split h
  rw [allW,full_sq,card_array h,←marked_permanent] at e
  apply le_of_mul_le_mul_left _ (fac_pos n)
  rw [e]
  linarith only [branch_le h]

end Remainder
