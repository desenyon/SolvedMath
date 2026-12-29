module
public import P.Score

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {F : Type} {m n k : ℕ}
def alone (i : Fin (n+1)) (A : Arr (Cell F) (n+1) m) :=
  empty (tr A i) ∧ full (eraseRow i A)

theorem alone_unique {i j : Fin (n+1)} {A : Arr (Cell F) (n+1) m}
    (a : alone i A) (b : alone j A) : i=j := by
  by_contra z
  exact full_eraseRow.mp b.2 i z a.1

theorem full_extend (A : Arr (Cell F) n m) (y : V (Cell F) n)
    (a : full A) : full (add y A) := by
  intro i b
  exact a i (fun j => by simpa only [tr,add_succ] using b j.succ)

variable [Field F]
def clean (v : Cell F) := v.2=true ∧ v.1≠0
def fresh (i : Fin (n+1)) (A : Arr (Cell F) (n+1) m) (y : V (Cell F) (n+1)) :=
  alone i A ∧ clean (y i)

theorem fresh_full {i : Fin (n+1)} {A : Arr (Cell F) (n+1) m}
    {y : V (Cell F) (n+1)} (a : fresh i A y) : full (add y A) := by
  intro j b
  by_cases e : j=i
  · subst j
    exact Bool.noConfusion (a.2.1.symm.trans (b 0))
  apply full_eraseRow.mp a.1.2 j e
  intro k
  simpa only [tr,add_succ] using b k.succ

def success (A : Arr (Cell F) (n+1) m) (y : V (Cell F) (n+1)) :=
  ind (full A) + ∑ i, ind (fresh i A y)

theorem success_le (A : Arr (Cell F) (n+1) m) (y : V (Cell F) (n+1)) :
    success A y ≤ ind (full (add y A)) := by
  rw [success]
  by_cases g : ∃ i, fresh i A y
  · obtain ⟨i,h⟩ := g
    rw [sum_eq_single_of_mem i (mem_univ i),yes h,no (fun a : full A => a i h.1.1),
      yes (fresh_full h),zero_add]
    intro j _ v
    exact no fun a => v (alone_unique a.1 h.1)
  push Not at g
  simp only [g,ind,sum_const_zero,_root_.add_zero,ite_false]
  exact ind_mono (full_extend A y)

variable [Fintype F]
theorem separate_score (A : Arr (Cell F) (n+1) m) (y : V (Cell F) (n+1))
    (k : ℕ) (z : F) :
    |score k z (add y A) -
      (ind (full A)*score k z (add y A) + ∑ i, ind (fresh i A y)*score k z (add y A))| ≤
    ind (full (add y A)) - success A y := by
  rw [← sum_mul,← add_mul,← success,← one_sub_mul,abs_mul]
  have g := success_le A y
  have u : 0 ≤ success A y := add_nonneg (ind_nonneg _) (sum_nonneg fun _ _ => ind_nonneg _)
  have a := sub_nonneg.mpr (g.trans (ind_le_one _))
  rw [abs_of_nonneg a]
  refine (mul_le_mul_of_nonneg_left (score_le _ _ _) a).trans ?_
  by_cases h : full (add y A)
  · rw [yes h,mul_one]
  rw [no h] at g ⊢
  linarith

theorem avg_support {X : Type} [Fintype X] (l : Dist X) {f g : X → ℝ}
    (h : ∀ x, l.wt x ≠ 0 → f x ≤ g x) : avg l f ≤ avg l g := by
  refine sum_le_sum fun x _ => ?_
  by_cases a : l.wt x = 0
  · simp [a]
  exact mul_le_mul_of_nonneg_left (h x a) (l.pos _)
