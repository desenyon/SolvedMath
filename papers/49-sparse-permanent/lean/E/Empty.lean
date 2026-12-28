module
public import E.Graph

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {p : ℝ} {n : ℕ}

omit [Fintype F] in
theorem active_rows {A : Arr F n n} (h : pm A ≠ 0) (i : Fin n) : A i ≠ 0 := by
  intro e
  apply h
  rw [pm,Matrix.permanent]
  apply sum_eq_zero
  intro σ _
  exact prod_eq_zero (mem_univ (σ.symm i)) (by simp [e])

theorem nonzero_cost (F : Type) [Field F] [Fintype F] (n : ℕ)
    (h : 0 ≤ p) (u : p ≤ 1) :
    1 - law F n p 0 ≤ exp (-(n*(1-p)^n)) := by
  let d := joint (fun _ : Fin n => coin F p h u)
  have r : ∑ y, d.wt y * ind (y ≠ 0) = 1-(1-p)^n := by
    have w : d.wt 0 = (1-p)^n := by simp [d,joint,coin]
    have a (y : V F n) : d.wt y * ind (y ≠ 0) = d.wt y - if y=0 then d.wt 0 else 0 := by
      by_cases e : y=0 <;> simp [e]
    simp only [a,sum_sub_distrib,d.total,sum_ite_eq',mem_univ,↓reduceIte,w]
  have b := Fintype.prod_sum (κ:=fun _ : Fin n => V F n)
    (fun _ y => d.wt y * ind (y ≠ 0))
  simp only [r,prod_const,card_univ,Fintype.card_fin] at b
  have q (A : Arr F n n) :
      1 - ind (pm A = 0) ≤ ∏ i, ind (A i ≠ 0) := by
    by_cases a : pm A = 0
    · rw [yes a,sub_self]
      exact prod_nonneg fun _ _ => ind_nonneg _
    simp [a,active_rows a]
  have t := avg_le (entries (graphLaw F n h u)) q
  rw [avg_sub,avg_const,← show law F n p 0 =
      avg (entries (graphLaw F n h u)) (fun A => ind (pm A = 0)) from graph_law h u 0] at t
  apply t.trans
  have x : avg (entries (graphLaw F n h u)) (fun A => ∏ i, ind (A i ≠ 0)) = (1-(1-p)^n)^n := by
    rw [b]
    simp only [prod_mul_distrib]
    rfl
  rw [x,← mul_neg,exp_nat_mul]
  have o : (1-p)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact pow_le_pow_left₀ (sub_nonneg.mpr o)
    (by linarith [add_one_le_exp (-((1-p)^n))]) _

theorem few_bound (F : Type) [Field F] [Fintype F] (n : ℕ) (a : 1 ≤ (n:ℝ))
    (h : 0 ≤ p) (b : n*p ≤ log n/4) :
    |law F n p 0 - 1| ≤ exp (-exp (log n/2)) := by
  have v : 0 < (n:ℝ) := by linarith
  have l : p ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ v
    linarith [log_le_sub_one_of_pos v]
  have u : p ≤ 1 := by linarith
  have e : exp (-2*p) ≤ 1-p := by
    have y := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1-p by linarith))
    rw [log_inv] at y
    have g : (1-p)⁻¹ ≤ 1+2*p := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [← le_log_iff_exp_le (by linarith)]
    linarith
  have q : exp (log n/2) ≤ n*(1-p)^n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le e n) v.le)
    rw [← exp_nat_mul]
    calc
      _ ≤ exp (log n + n*(-2*p)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_log v]
  have s : law F n p 0 ≤ 1 := (graph_law h u _).trans_le (pr_le _ _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr s)]
  exact (nonzero_cost F n h u).trans (exp_le_exp.mpr (neg_le_neg q))
