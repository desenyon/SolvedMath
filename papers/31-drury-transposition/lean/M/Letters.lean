module
public import M.Chain
public import M.Decay
public import M.Fibers
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Remainder
open Equiv Finset
abbrev D := Fin 3
variable {I : Type} [Fintype I]

def count (x : I → D) (d : D) := ∑ i, if x i = d then 1 else (0:ℕ)

theorem count_card (x : I → D) (d : D) :
    count x d = Fintype.card {i // x i = d} := by
  rw [Fintype.card_subtype,card_filter]; rfl

theorem count_comp (x : I → D) (σ : Perm I) (d : D) :
    count (x ∘ σ) d = count x d :=
  Equiv.sum_comp σ (fun i => if x i = d then 1 else (0:ℕ))

theorem count_total (x : I → D) : count x 0 + count x 1 + count x 2 = Fintype.card I := by
  unfold count
  rw [←sum_add_distrib,←sum_add_distrib]
  have e (a : D) : (if a = 0 then 1 else (0:ℕ)) + (if a = 1 then 1 else 0) +
      (if a = 2 then 1 else 0) = 1 := by fin_cases a <;> decide
  simp only [e,sum_const,card_univ,smul_eq_mul,mul_one]

theorem count_all (x : I → D) (d : D) (h : count x d = Fintype.card I) :
    x = fun _ => d := by
  rw [count_card,Fintype.card_subtype,←card_univ] at h
  have he := eq_of_subset_of_card_le (filter_subset _ _) h.ge
  funext i
  exact (mem_filter.mp (show i ∈ univ.filter (fun j => x j = d) by rw [he]; simp)).2

theorem count_const (a b : D) :
    count (fun _ : I => a) b = if a=b then Fintype.card I else 0 := by
  by_cases e : a=b <;> simp [count,e]

theorem prod_count {R : Type} [CommMonoid R] (x : I → D) (f : D → R) :
    ∏ i, f (x i) = f 0 ^ count x 0 * f 1 ^ count x 1 * f 2 ^ count x 2 := by
  rw [← Fintype.prod_fiberwise x (fun i => f (x i))]
  have a (d : D) : (∏ i : {i // x i = d}, f (x i.val)) = f d ^ count x d := by
    have e (i : {i // x i = d}) : x i.val = d := i.property
    simp only [e,prod_const,card_univ,count_card]
  simp only [a,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rw [mul_assoc]
  rfl

variable {s l : ℕ}

theorem count_fin (x : Fin s → D) : count x 0 + count x 1 + count x 2 = s :=
  (count_total x).trans (Fintype.card_fin _)

def toll (l : ℕ) (x : Fin s → D) : ℝ :=
  (1 + ((count x 1+count x 2:ℕ):ℝ))*slice l s (count x 1) (count x 2)

theorem toll_nn (hs : 1 ≤ s) (sl : s ≤ l) (x : Fin s → D) : 0 ≤ toll l x :=
  mul_nonneg (by positivity) (slice_nn hs sl _ _)

theorem toll_sum (hs : 1 ≤ s) (sl : s ≤ l) :
    ∑ x : Fin s → D, toll l x ≤ mass l s := by
  let f := fun d : D => if d = 2 then axis l s else side l s
  have fn (d : D) : 0 ≤ f d := by
    unfold f
    split
    · exact (axis_pos hs sl).le
    · exact side_nn _ _
  let z := fun _ : Fin s => (0 : D)
  have a (x : Fin s → D) : toll l x ≤
      (if x = z then 1 else 0) + (1+s:ℝ)*∏ i, f (x i) := by
    have ce := count_fin x
    unfold toll slice
    split
    next e =>
      have ex : x = z := count_all x 0 (by rw [Fintype.card_fin]; omega)
      rw [ite_eq_left ex,e,Nat.cast_zero,add_zero,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (prod_nonneg fun _ _ => fn _))
    next e =>
      apply le_add_of_nonneg_of_le (by split <;> norm_num)
      rw [prod_count x f,show f 0 = side l s by rfl,show f 1 = side l s by rfl,
        show f 2 = axis l s by rfl,←pow_add,show count x 0 + count x 1 = s - count x 2 by omega]
      exact mul_le_mul_of_nonneg_right (by gcongr; omega)
        (mul_nonneg (pow_nonneg (side_nn _ _) _) (pow_nonneg (axis_pos hs sl).le _))
  have g : (∑ x : Fin s → D, ∏ i, f (x i)) = (side l s + side l s + axis l s)^s := by
    rw [←Fintype.prod_sum (κ:=fun _ : Fin s => D) (fun _ d => f d),prod_const,
      card_univ,Fintype.card_fin]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
    rfl
  refine le_trans (sum_le_sum fun x _ => a x) ?_
  rw [sum_add_distrib,Fintype.sum_ite_eq',←mul_sum,g]
  exact le_rfl

end Remainder
