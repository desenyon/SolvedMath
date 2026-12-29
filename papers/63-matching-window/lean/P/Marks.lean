module
public import P.Seed

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Fintype F] {m n : ℕ}

def empty (x : V (Cell F) n) := ∀ i, (x i).2=false
def live (A : Arr (Cell F) n m) := ∀ j, ¬ empty (A j)
def full (A : Arr (Cell F) n m) := live (tr A)

omit [Fintype F] in
theorem live_add (x : V (Cell F) n) (A : Arr (Cell F) n m) :
    live (add x A) ↔ ¬ empty x ∧ live A := by
  simp [live,Fin.forall_fin_succ]

omit [Fintype F] in
theorem empty_flag (x : V (Cell F) n) :
    ind (empty x) = ∏ i, ind ((x i).2=false) := by
  by_cases h : empty x
  · rw [yes h]; exact (prod_eq_one fun i _ => yes (h i)).symm
  rw [no h]
  unfold empty at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (no hi)).symm

variable [Field F] {p : ℝ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem empty_prob (h : ∀ i, Good p (w i) (d i)) :
    pr (joint d) empty = blank p (total w) := by
  rw [pr]
  simp only [empty_flag]
  rw [avg_prod d (fun _ x => ind (x.2=false))]
  have u (i : Fin n) : avg (d i) (fun x => ind (x.2=false)) = blank p (w i) :=
    (h i).none
  simp only [u,blank,total,mul_sum,← sum_neg_distrib,← exp_sum]

theorem empty_value (h : ∀ i, Good p (w i) (d i)) {x : V (Cell F) n}
    (z : (joint d).wt x ≠ 0) (a : empty x) : (fun i => (x i).1) = 0 := by
  funext i
  exact (h i).loose _ (fun b => z (prod_eq_zero (mem_univ i) b)) (a i)

theorem live_prob (h : ∀ i, Good p (w i) (d i)) (m : ℕ) :
    pr (table d m) live = (1-blank p (total w))^m := by
  have u (A : Arr (Cell F) n m) : ind (live A) = ∏ j, (1-ind (empty (A j))) := by
    by_cases a : live A
    · rw [yes a]
      exact (prod_eq_one fun i _ => by rw [no (a i),sub_zero]).symm
    rw [no a]; unfold live at a; push Not at a
    obtain ⟨i,hi⟩ := a
    exact (prod_eq_zero (mem_univ i) (by rw [yes hi,sub_self])).symm
  rw [pr,table,entries]
  simp only [u]
  rw [avg_prod (fun _ : Fin m => joint d) (fun _ x => 1-ind (empty x))]
  simp only [avg_sub,avg_const,prod_const,card_univ,Fintype.card_fin]
  rw [← empty_prob h]; rfl

def fuse (e : Perm (Fin (n+2))) (A : Arr (Cell F) (n+2) m) :=
  tr (add (fun j => combine (A j (e 0),A j (e (Fin.succ 0))))
    (fun i : Fin n => tr A (e i.succ.succ)))

def fuseLaw (e : Perm (Fin (n+2))) (d : Fin (n+2) → Dist (Cell F)) :=
  add (couple (d (e 0)) (d (e (Fin.succ 0)))) (fun i : Fin n => d (e i.succ.succ))

omit [Fintype F] in
theorem value_fuse (e : Perm (Fin (n+2))) (A : Arr (Cell F) (n+2) m) :
    value (fuse e A) = merge e (value A) := by
  funext j i
  cases i using Fin.cases <;> simp [fuse,value,merge,tr,combine]

omit [Fintype F] in
theorem live_fuse (e : Perm (Fin (n+2))) (A : Arr (Cell F) (n+2) m) :
    live (fuse e A) ↔ live A := by
  have q (x : V (Cell F) (n+2)) : empty x ↔ ∀ i, (x (e i)).2=false :=
    (Equiv.forall_congr_right (q:=fun i => (x i).2=false) e).symm
  unfold live
  apply forall_congr'
  intro j
  rw [q (A j)]
  simp [empty,fuse,tr,Fin.forall_fin_succ,combine,and_assoc]

omit [Fintype F] in
theorem full_fuse (e : Perm (Fin (n+2))) {A : Arr (Cell F) (n+2) m} (h : full A) :
    full (fuse e A) := by
  intro i g
  cases i using Fin.cases with
  | zero =>
    apply h (e 0)
    intro j
    have a := g j
    simp only [tr,fuse,add_zero,combine,Bool.or_eq_false_iff] at a
    exact a.1
  | succ i => exact h (e i.succ.succ) g
