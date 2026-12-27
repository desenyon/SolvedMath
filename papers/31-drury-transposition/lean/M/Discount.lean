module
public import M.Toll

@[expose] public section
noncomputable section
namespace Remainder
open Finset Modulus Real Equiv Sum
open scoped Classical

theorem square_root_le {a b : ℝ} (hb : 0 ≤ b) (e : a^2 ≤ b^2) : a ≤ b := by
  nlinarith

variable [Start] {n l : ℕ}

def bill (x : State n l) : ℝ := ∏ s : Rings l, toll l (layer x s)

theorem bill_nn (x : State n l) : 0 ≤ bill x :=
  prod_nonneg fun s _ => toll_nn (bounds s).1 (bounds s).2 _

theorem bill_one : bill (fun _ : Idx n l => (0:D)) = 1 := by
  apply prod_eq_one
  intro s _
  change toll l (fun _ : Fin s.val => (0:D)) = 1
  simp [toll,slice,count_const,show (0:D) ≠ 1 by decide,show (0:D) ≠ 2 by decide]

theorem bill_ineq (x : State n l) :
    (∏ s, slice l s.val (count (layer x s) 1) (count (layer x s) 2)) ≤ bill x := by
  apply prod_le_prod₀
  · exact fun s _ => slice_nn (bounds s).1 (bounds s).2 _ _
  intro s _
  exact le_mul_of_one_le_left (slice_nn (bounds s).1 (bounds s).2 _ _)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem ratio_eq (n v w : ℕ) : billRatio n v w =
    ratio n v w * ((w:ℝ)+1) * charge (v+w) := by
  unfold billRatio ratio pairCost fac
  rw [Nat.factorial_succ w]; push_cast; ring

theorem charged (h : Scale n l) (x : State n l) (e : rim x = (fun _ => 0))
    (g : survives x) :
    (‖weighted (array n l) x‖ * size (project id (atom x)))^2 *
      charge (count x 1 + count x 2) ≤ (fac n * bill x)^2 := by
  have a := chain h (fun s => count (layer x s) 1) (fun s => count (layer x s) 2)
    (fun s => by have := count_fin (layer x s); omega) (survives_layer g)
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (fac_nn _) (prod_nonneg
    fun s _ => slice_nn (bounds s).1 (bounds s).2 _ _))
    (mul_le_mul_of_nonneg_left (bill_ineq x) (fac_nn n)) 2)
  rw [weighted,mul_pow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    weight,sq_sqrt (by positivity),kernel_sq,card_array h,norm_word x e]
  simp only [count_split x 1,count_split x 2,e,count_const,show (0:D) ≠ 1 by decide,
    show (0:D) ≠ 2 by decide,↓reduceIte,zero_add]
  rw [ratio_eq] at a
  linarith only [mul_le_mul_of_nonneg_left a (fac_nn n)]

def discount := exp (-(first:ℝ)/16)

theorem discount_sq : discount^2 * exp ((first:ℝ)/8) = 1 := by
  rw [discount,sq,←exp_add,←exp_add,show -(first:ℝ)/16 + -first/16 + first/8 = 0 by ring,exp_zero]

theorem cost_estimate (h : Scale n l) (x : State n l) :
    ‖piece x‖ * size (project id (atom x)) ≤
    fac n * ((if x = (fun _ => 0) then 1 else 0) +
      discount * (if rim x = (fun _ => 0) then bill x else 0)) := by
  have a := fac_nn n
  have b := bill_nn x
  have d : 0 < discount := exp_pos _
  unfold piece sift
  split
  next e =>
    split
    next g =>
      have c := charged h x e g
      by_cases hx : x = fun _ => 0
      · subst x
        rw [bill_one,count_const,count_const] at c
        simp only [show (0:D) ≠ 1 by decide,show (0:D) ≠ 2 by decide,↓reduceIte,
          zero_add,charge,mul_one] at c
        rw [ite_eq_left rfl]
        exact (square_root_le a c).trans (le_mul_of_one_le_right a
          (le_add_of_nonneg_right (mul_nonneg d.le b)))
      · have hn : count x 1 + count x 2 ≠ 0 := by
          intro hz; exact hx (count_all x 0 (by have := count_total x; omega))
        rw [charge,ite_eq_right hn] at c
        rw [ite_eq_right hx,zero_add]
        apply square_root_le (by positivity)
        have v := mul_le_mul_of_nonneg_left c (sq_nonneg discount)
        rw [←mul_assoc,mul_comm (discount^2),mul_assoc,discount_sq,mul_one] at v
        exact v.trans_eq (by ring)
    next => rw [norm_zero,zero_mul]; split <;> positivity
  next => rw [norm_zero,zero_mul]; split <;> positivity

theorem total_bill (h : Scale n l) :
    (∑ x : State n l, if rim x = (fun _ => 0) then bill x else 0) ≤ reserve := by
  let A := Fin (n-tri l)
  let F := fun (p : (A → D) × (Body l → D)) =>
    if p.1 = (fun _ => 0) then ∏ s : Rings l, toll l (fun j => p.2 ⟨s,j⟩) else 0
  have e : (∑ x : State n l, if rim x = (fun _ => 0) then bill x else 0) =
      ∑ p, F p := by
    exact Fintype.sum_equiv (sumArrowEquivProdArrow A (Body l) D) _ _ (fun _ => rfl)
  rw [e,Fintype.sum_prod_type]
  unfold F
  rw [sum_comm]
  refine le_trans (sum_le_sum fun y _ => le_of_eq (Fintype.sum_ite_eq' (fun _ : A => (0:D))
    (fun _ => ∏ s : Rings l, toll l (fun j => y ⟨s,j⟩)))) ?_
  exact toll_total h.pos

theorem piece_bound (h : Scale n l) :
    size (project id (piece (n:=n) (l:=l))) ≤ fac n * (1+discount*reserve) := by
  refine (kernel_bound _).trans ((sum_le_sum fun x _ => cost_estimate h x).trans ?_)
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (total_bill h) (exp_pos _).le)) (fac_nn _)

end Remainder
