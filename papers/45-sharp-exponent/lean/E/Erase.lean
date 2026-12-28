module
public import E.Triple

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

def rate (u : V F (n+1)) := av (fun A : Arr F n (n+1) => score (pm (prepend u A)))

theorem rate_perm (u : V F (n+1)) (e : Perm (Fin (n+1))) :
    rate u = rate (fun i => u (e i)) := by
  rw [rate,rate,av_perm e.symm]
  apply av_eq
  intro A
  congr 1
  rw [← pm_cols _ e]
  simp [prepend]
  rfl

omit [Fintype F] in
theorem affine_pm (B : Arr F (n+1) n) (x : V F n) (a : F) :
    pm (add (add a x) B) =
    a * pm (fun i => cut 0 (B i)) + pm (add (add 0 x) B) := by
  rw [laplace,laplace (add (add 0 x) B),Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [add_succ,add_zero,zero_mul,zero_add]

theorem erase0 (u : V F n) (a : F) : rate (add a u) ≤ rate (add 0 u) := by
  unfold rate
  rw [av_cons,av_swap,av_cons (f:=fun A : Arr F n (n+1) => score (pm (prepend (add 0 u) A))),av_swap
    (f:=fun x A => score (pm (prepend (add 0 u) (add x A))))]
  apply av_le
  intro A
  let B := prepend u A
  have e (x : V F n) (t : F) : prepend (add t u) (add x A) = add (add t x) B := by
    funext i
    cases i using Fin.cases <;> simp [prepend,B]
  simp only [e]
  let L (x : V F n) := pm (add (add 0 x) B)
  have h (x y : V F n) (b : F) : L (x+b • y) = L x + b*L y := by
    have g : add 0 (x+b • y) = add 0 x + b • add 0 y := by
      funext i
      cases i using Fin.cases <;> simp
    unfold L
    rw [g,linear_pm]
  apply le_trans (le_of_eq (av_eq fun x => congrArg score (affine_pm B x a)))
  rw [score_linear L h]
  have g := score_linear L h 0
  simp only [zero_add,score_zero,mul_one] at g
  apply le_trans _ (le_of_eq g.symm)
  exact mul_le_of_le_one_right (ind_nonneg _) (score_le _)

theorem erase_at (u v : V F (n+1)) (i : Fin (n+1)) (h : v i = 0)
    (g : ∀ j, j ≠ i → u j = v j) : rate u ≤ rate v := by
  have e : cut i u = cut i v := funext fun j => g _ (skipAt_ne i j)
  rw [rate_perm u (swap 0 i),rate_perm v (swap 0 i),← head_cut,← head_cut,e,h]
  exact erase0 _ _

theorem erase_many (u v : V F (n+1)) (h : ∀ i, u i = v i ∨ v i = 0) : rate u ≤ rate v := by
  let w (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ s then v i else u i
  have l (s : Finset (Fin (n+1))) : rate u ≤ rate (w s) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      apply ih.trans
      have a (j) (b : j ≠ i) : w s j = w (insert i s) j := by simp [w,b]
      rcases h i with r|r
      · have g : w s = w (insert i s) := by
          funext j
          by_cases b : j=i
          · subst j; simp [w,r]
          exact a j b
        rw [g]
      exact erase_at _ _ i (by simp [w,r]) a
  simpa [w] using l univ
