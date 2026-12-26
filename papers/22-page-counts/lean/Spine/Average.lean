module
public import Spine.Strategy
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Spine
open Finset Real
variable {A I : Type} [Fintype A] [Fintype I]

noncomputable def avg (f : A → ℝ) := (∑ x, f x) / Fintype.card A

theorem avg_congr {f g : A → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by rw [funext h]

theorem avg_le {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

@[simp] theorem avg_const [Nonempty A] (a : ℝ) : avg (fun _ : A => a) = a := by
  have h : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [avg,h]

theorem avg_sum (f : A → I → ℝ) :
    avg (fun x => ∑ i, f x i) = ∑ i, avg (fun x => f x i) := by
  unfold avg; simp_rw [div_eq_mul_inv]; rw [sum_comm,sum_mul]

theorem avg_comm (f : A → I → ℝ) :
    avg (fun x => avg (f x)) = avg (fun i => avg (fun x => f x i)) := by
  unfold avg; simp_rw [div_eq_mul_inv]; rw [← sum_mul,← sum_mul,sum_comm,mul_right_comm]

theorem avg_exp [Nonempty A] (f : A → ℝ) :
    exp (avg f) ≤ avg (fun x => exp (f x)) := by
  have h : ∀ x, exp (avg f) * (f x - avg f + 1) ≤ exp (f x) := by
    intro x
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans
    rw [← exp_add]; ring_nf; exact le_rfl
  apply le_trans _ (avg_le h)
  have hn : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold avg
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ hn]
  simp [hn]

theorem avg_swap [Nonempty A] [Nonempty I]
    (E : I → Equiv.Perm A) (P : A → Prop) [DecidablePred P]
    (h : ∀ a i j, P (E i a) → P (E j a) → i = j) :
    avg (fun a => if P a then 1 else 0) ≤ 1/(Fintype.card I:ℝ) := by
  have hh : ∀ a, avg (fun i => if P (E i a) then 1 else 0) ≤ 1/(Fintype.card I:ℝ) := by
    intro a
    unfold avg
    rw [sum_boole]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ho : #(univ.filter fun i => P (E i a)) ≤ 1 :=
      card_le_one.mpr fun i hi j hj => h a i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact_mod_cast ho
  have he := avg_le hh
  rw [avg_comm,avg_const] at he
  have e : ∀ i, avg (fun a => if P (E i a) then 1 else 0) =
      avg (fun a => if P a then 1 else 0) := by
    intro i
    unfold avg
    exact congrArg (fun r : ℝ => r / Fintype.card A) (Equiv.sum_comp (E i) (fun a => if P a then (1:ℝ) else 0))
  simp_rw [e,avg_const] at he
  exact he
