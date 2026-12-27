module
public import M.Toll
public import M.Kernel

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum
open scoped Classical
variable {n l : ℕ}

theorem square_root_le {a b : ℝ} (hb : 0 ≤ b) (e : a^2 ≤ b^2) : a ≤ b := by
  nlinarith

theorem unit_estimate (h : Scale n l) (x : State n l) (e : rim x = (fun _ => 0))
    (g : survives x) :
    ‖word (array n l) x‖ * size (project id (atom x)) ≤
    fac n * ∏ s, slice l s.val (count (layer x s) 1) (count (layer x s) 2) := by
  refine square_root_le (mul_nonneg (fac_nn _) (prod_nonneg fun s _ =>
    slice_nn (bounds s).1 (bounds s).2 _ _)) ?_
  rw [mul_pow,kernel_sq,card_array h,count_split x 1,count_split x 2,e,norm_word x e]
  simp only [count_const,show (0:D) ≠ 1 by decide,show (0:D) ≠ 2 by decide,
    ↓reduceIte,zero_add]
  rw [mul_left_comm, mul_comm (_ ^ (2:ℕ)) (ratio _ _ _),mul_pow,sq (fac _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (chain h _ _ (fun s => by
    have := count_fin (layer x s); omega) (survives_layer g)) (fac_nn _)

def bill (x : State n l) : ℝ := ∏ s : Rings l, toll l (layer x s)

theorem bill_nn (x : State n l) : 0 ≤ bill x :=
  prod_nonneg fun s _ => toll_nn (bounds s).1 (bounds s).2 _

theorem cost_estimate (h : Scale n l) (x : State n l) :
    ‖errorPart x‖ * size (project id (atom x)) ≤
    fac n * (if rim x = (fun _ => 0) then bill x else 0) := by
  unfold errorPart sift
  split
  next e =>
    split
    next g =>
      rw [missed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (loss_nn x),mul_assoc]
      refine le_trans (mul_le_mul (loss_le h x) (unit_estimate h x e g)
        (mul_nonneg (norm_nonneg _) (size_nn _))
        (prod_nonneg fun _ _ => by unfold missedCount; positivity)) ?_
      unfold bill toll missedCount
      rw [prod_mul_distrib,mul_left_comm]
    next =>
      rw [norm_zero,zero_mul]
      exact mul_nonneg (fac_nn _) (bill_nn _)
  next => simp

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

theorem error_bound (h : Scale n l) :
    size (project id (errorPart (n:=n) (l:=l))) ≤ fac n * reserve := by
  refine (kernel_bound _).trans ((sum_le_sum fun x _ => cost_estimate h x).trans ?_)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (total_bill h) (fac_nn _)

end Remainder
