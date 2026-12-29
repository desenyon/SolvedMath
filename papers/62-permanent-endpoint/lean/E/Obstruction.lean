module
public import E.UniformRow

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {p : ℝ} {n : ℕ}

def spike (F : Type) [Field F] [Fintype F] (n : ℕ) (h : 0 ≤ p) (u : p ≤ 1) :
    Laws F (n+1) (n+1) :=
  add (fun _ => flat F) (fun _ _ => coin F p h u)

theorem no_empty (F : Type) [Field F] [Fintype F] (n : ℕ) (h : 0 ≤ p) (u : p ≤ 1) :
    avg (entries (rest (spike F n h u))) (fun A => ∏ i, ind (A i ≠ 0)) ≤
      exp (-(n*(1-p)^(n+1))) := by
  let d := joint (fun _ : Fin (n+1) => coin F p h u)
  have r : ∑ y, d.wt y * ind (y ≠ 0) = 1-(1-p)^(n+1) := by
    have w : d.wt 0 = (1-p)^(n+1) := by simp [d,joint,coin]
    have a (y : V F (n+1)) : d.wt y * ind (y ≠ 0) = d.wt y - if y=0 then d.wt 0 else 0 := by
      by_cases e : y=0 <;> simp [e]
    simp only [a,sum_sub_distrib,d.total,sum_ite_eq',mem_univ,↓reduceIte,w]
  have b := Fintype.prod_sum (κ:=fun _ : Fin n => V F (n+1))
    (fun _ y => d.wt y * ind (y ≠ 0))
  simp only [r,prod_const,card_univ,Fintype.card_fin] at b
  have x : avg (entries (rest (spike F n h u))) (fun A => ∏ i, ind (A i ≠ 0)) =
      (1-(1-p)^(n+1))^n := by
    rw [b]
    simp only [prod_mul_distrib]
    rfl
  rw [x,← mul_neg,exp_nat_mul]
  have o : (1-p)^(n+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact pow_le_pow_left₀ (sub_nonneg.mpr o)
    (by linarith [add_one_le_exp (-((1-p)^(n+1)))]) _

theorem conditional_zero (A : Arr F (n+1) n) :
    1 - (1-1/size F)*(∏ i, ind (A i ≠ 0)) ≤
      pr (joint (fun _ => flat F)) (fun x => pm (add x A) = 0) := by
  by_cases g : ∀ i, A i ≠ 0
  · have f : (∏ i, ind (A i ≠ 0)) = 1 := prod_eq_one fun i _ => yes (g i)
    rw [f,mul_one,sub_sub_cancel]
    have v := uniform_floor (co A)
    unfold pr at v
    simp only [co_lin] at v
    exact v
  push Not at g
  obtain ⟨i,hi⟩ := g
  have e (x : V F (n+1)) : pm (add x A) = 0 := by
    rw [pm,Matrix.permanent]
    apply sum_eq_zero
    intro σ _
    exact prod_eq_zero (mem_univ (σ.symm i.succ)) (by simp [hi])
  rw [prod_eq_zero (mem_univ i) (no (not_not.mpr hi))]
  simp [pr,e]

theorem spike_bias (F : Type) [Field F] [Fintype F] (n : ℕ) (h : 0 ≤ p) (u : p ≤ 1) :
    (1-1/size F)*(1-exp (-(n*(1-p)^(n+1)))) ≤
      pr (entries (spike F n h u)) (fun X => pm X = 0) - 1/size F := by
  have q : 1 ≤ size F := by unfold size; exact_mod_cast Fintype.card_pos (α:=F)
  have s : 0 ≤ 1-1/size F := by rw [sub_nonneg,div_le_iff₀ (size_pos _)];linarith
  have t := avg_le (entries (rest (spike F n h u))) conditional_zero
  rw [avg_sub,avg_const,avg_mul] at t
  rw [pr,split_entries]
  rw [show spike F n h u 0 = (fun _ => flat F) by rfl]
  unfold pr at t
  linarith only [t,mul_le_mul_of_nonneg_left (no_empty F n h u) s]
