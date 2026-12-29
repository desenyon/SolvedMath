module
public import P.Target

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical

variable {F X : Type} [Fintype X] [Fintype F] {n m : ℕ}

theorem one_joint (d : Fin (n+1) → Dist X) (i : Fin (n+1)) (f : X → V X n → ℝ) :
    avg (joint d) (fun A => f (A i) (cut i A)) =
      avg (d i) (fun x => avg (joint (cut i d)) (f x)) := by
  have r := perm_avg d (swap 0 i) (fun A => f (A 0) (fun j => A j.succ))
  simp only [swap_apply_left] at r
  conv at r => rhs; rw [split_avg,avg_comm]
  simp only [add_zero,add_succ,swap_apply_left] at r
  exact r

theorem one_row (d : Fin (n+1) → Dist (Cell F)) (i : Fin (n+1))
    (f : V (Cell F) m → Arr (Cell F) n m → ℝ) :
    avg (table d m) (fun A => f (tr A i) (eraseRow i A)) =
      avg (joint (fun _ : Fin m => d i)) (fun x => avg (table (cut i d) m) (f x)) := by
  let g := fun x (B : Arr (Cell F) m n) => f x (tr B)
  refine (transpose_avg (fun _ : Fin m => d) (fun A => g (A i) (cut i A))).trans ?_
  unfold entries
  rw [one_joint _ i g]
  apply avg_eq
  intro x
  exact transpose_avg (tr (fun _ : Fin m => cut i d)) (f x)

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h,ind]

omit [Fintype F] in
theorem slot_or_cut (i : Fin (n+1)) (j : Fin (n+1)) :
    j=i ∨ ∃ k, skipAt i k=j := by
  obtain ⟨k,rfl⟩ := (swap 0 i).surjective j
  cases k using Fin.cases with
  | zero => exact Or.inl (swap_apply_left _ _)
  | succ k => exact Or.inr ⟨k,rfl⟩

omit [Fintype F] in
theorem live_eraseRow {A : Arr (Cell F) (n+1) m} {i : Fin (n+1)}
    (h : empty (tr A i)) : live A ↔ live (eraseRow i A) := by
  constructor
  · intro a j b
    apply a j
    intro k
    rcases slot_or_cut i k with rfl|⟨l,rfl⟩
    · exact h j
    exact b l
  · intro a j b
    exact a j (fun k => b _)

omit [Fintype F] in
theorem full_eraseRow {A : Arr (Cell F) (n+1) m} {i : Fin (n+1)} :
    full (eraseRow i A) ↔ ∀ j, j ≠ i → ¬empty (tr A j) := by
  constructor
  · intro h j g
    obtain ⟨k,rfl⟩ := (slot_or_cut i j).resolve_left g
    exact h k
  exact fun h j => h _ (skipAt_ne i j)

theorem full_prod (d : Fin n → Dist (Cell F)) (m : ℕ) :
    pr (table d m) full =
      ∏ i, (1-(pr (d i) (fun x => x.2=false))^m) := by
  rw [pr,table]
  refine (transpose_avg (fun _ : Fin m => d) (fun A => ind (live A))).trans ?_
  have h (A : Arr (Cell F) m n) : ind (live A) = ∏ i, (1-ind (empty (A i))) := by
    by_cases g : live A
    · rw [yes g]
      exact (prod_eq_one fun j _ => by rw [no (g j),sub_zero]).symm
    rw [no g]
    unfold live at g
    push Not at g
    obtain ⟨i,u⟩ := g
    exact (prod_eq_zero (mem_univ i) (by rw [yes u,sub_self])).symm
  simp only [h,entries]
  rw [avg_prod _ (fun _ x => 1-ind (empty x))]
  apply prod_congr rfl
  intro i _
  rw [avg_sub,avg_const]
  simp only [empty_flag]
  rw [avg_prod _ (fun (_ : Fin m) (x : Cell F) => ind (x.2=false))]
  simp [pr,tr]
