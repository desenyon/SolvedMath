module
public import E.Sparse

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def tri (a b c : F) : V F (n+3) := add a (add b (add c 0))

theorem skip_two (A : Arr F (n+2) n) (x y z : V F (n+2)) :
    pm (cut (Fin.succ (Fin.succ 0)) (add x (add y (add z A)))) = bil A x y := by
  have e : cut (Fin.succ (Fin.succ 0)) (add x (add y (add z A))) = add y (add x A) := by
    funext j
    cases j using Fin.cases with
    | zero =>
      rw [cut,skipAt,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm)]
      simp only [add_zero,add_succ]
    | succ j =>
      cases j using Fin.cases with
      | zero => rw [cut,skipAt,swap_apply_right,add_zero,add_succ,add_zero]
      | succ j =>
        rw [cut,skipAt,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _)))]
        simp
  rw [e,bil_flip]
  rfl

theorem three_terms (A : Arr F (n+2) n) (x y z : V F (n+2)) (a b c : F) :
    pm (prepend (tri a b c) (add x (add y (add z A)))) =
    a * bil A y z + (b * bil A x z + c * bil A x y) := by
  let B := add x (add y (add z A))
  have e : pm (prepend (tri a b c) B) = ∑ i, tri (n:=n) a b c i * pm (cut i B) := by
    rw [← pm_tr,laplace]
    apply sum_congr rfl
    intro i _
    rw [← pm_tr (cut i B)]
    unfold tr cut prepend
    simp
  rw [e,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [tri,add_zero,add_succ,Pi.zero_apply,zero_mul,sum_const_zero,_root_.add_zero,
    B,cut_zero,cut_one,skip_two]
  rfl

variable [Fintype F]

theorem rate_three (odd : (2:F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    rate (tri (n:=n) a b c) ≤ (1/size F) * beta F (n+2) (n+1) + beta F (n+2) n := by
  have u := av_le (fun A : Arr F (n+2) n => triple_bound odd A ha hb hc)
  rw [av_add,av_mul,av_swap (fun A v => ind (Bad (add v A)))] at u
  have e : av (fun A : Arr F (n+2) n => triangle A a b c) = rate (tri (n:=n) a b c) := by
    unfold triangle rate
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n+2)]
    apply av_eq
    intro x
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n+1)]
    apply av_eq
    intro y
    rw [av_swap,av_cons (X:=V F (n+2)) (n:=n)]
    simp only [three_terms]
  rw [← e,beta,av_cons,beta]
  exact u

theorem rate_bound (odd : (2:F) ≠ 0) (u : V F (n+3)) :
    rate u ≤ (1/size F) * beta F (n+2) (n+1) + beta F (n+2) n + ind (thin u) := by
  by_cases h : thin u
  · rw [yes h]
    apply le_trans _ (le_add_of_nonneg_left (add_nonneg
      (mul_nonneg (one_div_nonneg.mpr (size_pos F).le) (beta_nonneg _ _ _)) (beta_nonneg _ _ _)))
    exact av_bound fun _ => score_le _
  rw [no h,_root_.add_zero]
  obtain ⟨e,a,b,c⟩ := triple_places u h
  rw [rate_perm u e]
  apply le_trans _ (rate_three (n:=n) odd a b c)
  apply erase_many
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => left; simp only [tri,add_succ,add_zero]
    | succ i =>
      cases i using Fin.cases with
      | zero => left; simp only [tri,add_succ,add_zero]
      | succ i => right; simp only [tri,add_succ,Pi.zero_apply]

theorem start_rec (odd : (2:F) ≠ 0) (n : ℕ) :
    beta F (n+3) (n+2) ≤ (1/size F)*beta F (n+2) (n+1) + beta F (n+2) n +
      ((n+3:ℕ):ℝ)^2 * size F^2 / size F^(n+3) := by
  rw [← score_square,av_prepend,av_swap]
  apply le_trans (av_le (rate_bound odd))
  rw [av_add,av_const]
  exact add_le_add (le_refl _) (sparse_bound F (by omega))
