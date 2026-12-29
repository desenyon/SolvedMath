module
public import E.Moments

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable {I : Type} {w : I → ℝ}

theorem am_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1/(a+b))^2 ≤ (1/a)*(1/b)/4 := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

theorem cost_two (h : ∀ i, 1 ≤ w i) (i j : I) :
    7/8*((1/w i)^2+(1/w j)^2) - 2*(1/w i)^2 * ind (i=j) ≤ lossMom w 2 i j := by
  rw [lossMom]
  by_cases e : i=j
  · subst j;rw [ite_eq_left rfl,yes rfl];linarith only [sq_nonneg (1/w i)]
  rw [ite_eq_right e,no e]
  have t := am_inv (show 0 < w i by linarith [h i]) (show 0 < w j by linarith [h j])
  linarith only [t,sq_nonneg (1/w i-1/w j)]

theorem cost_four (h : ∀ i, 1 ≤ w i) (i j : I) :
    (1/w i)^4+(1/w j)^4 - (1/w i)^2*(1/w j)^2/16 -
      2*(1/w i)^4 * ind (i=j) ≤ lossMom w 4 i j := by
  rw [lossMom]
  by_cases e : i=j
  · subst j;rw [ite_eq_left rfl,yes rfl];linarith only [sq_nonneg ((1/w i)^2)]
  rw [ite_eq_right e,no e]
  have t := am_inv (show 0 < w i by linarith [h i]) (show 0 < w j by linarith [h j])
  linarith only [pow_le_pow_left₀ (sq_nonneg _) t 2]

theorem cost_cross (h : ∀ i, 1 ≤ w i) (i j : I) :
    (lossMom w 2 i j)^2 ≤ 2*((1/w i)^4+(1/w j)^4) := by
  have t : lossMom w 2 i j ≤ (1/w i)^2+(1/w j)^2 := by
    rw [lossMom]
    split
    · positivity
    exact sub_le_self _ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ (loss_mom_nn h 2 i j) t 2,
    sq_nonneg ((1/w i)^2-(1/w j)^2)]

variable [Fintype I]

theorem cross_total (h : ∀ i, 1 ≤ w i) :
    ∑ i, ∑ j, (mom w 2 - lossMom w 2 i j)^2 ≤
    (size I^2-7/2*size I+4)*(mom w 2)^2 + 4*size I*mom w 4 := by
  have z : 0 ≤ mom w 2 := sum_nonneg fun _ _ => sq_nonneg _
  have m := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => cost_two h i j
  have t := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => cost_cross h i j
  have d (i : I) : ∑ j, ind (i=j) = 1 := by simp [ind]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,d,mul_one,card_univ] at m t
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  unfold size mom at *
  linarith only [t,mul_le_mul_of_nonneg_left m z]

theorem four_total (h : ∀ i, 1 ≤ w i) :
    ∑ i, ∑ j, (mom w 4 - lossMom w 4 i j) ≤
    (size I^2-2*size I+2)*mom w 4 + (mom w 2)^2/16 := by
  have m := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => cost_four h i j
  have d (i : I) : ∑ j, ind (i=j) = 1 := by simp [ind]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,← Finset.sum_mul,
    sum_const,nsmul_eq_mul,d,mul_one,card_univ] at m
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold size mom at *
  linarith only [m]
