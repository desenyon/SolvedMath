module
public import E.Profile

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n d : ℕ}

theorem size_ge (F : Type) [Field F] [Fintype F] : 2 ≤ size F := by
  unfold size
  exact_mod_cast Fintype.one_lt_card (α:=F)

theorem av_cut (i : Fin (m+1)) :
    av (fun A : Arr F n (m+1) => ind (prof A i = 0)) = beta F n m := by
  have g (A : Arr F n (m+1)) : prof (fun j => A (swap 0 i j)) 0 = prof A i := by
    rw [prof_perm,swap_apply_left]
  rw [← av_eq (f:=fun A => ind (prof (fun j => A (swap 0 i j)) 0 = 0))
    (fun A => congrArg ind (congrArg (· = 0) (g A)))]
  rw [← av_perm (swap 0 i) (fun A : Arr F n (m+1) => ind (prof A 0 = 0)),av_cons]
  simp only [prof_eq,cut_zero,beta,av_const]

theorem av_zeros (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    av (fun A : Arr F n (m+1) => zeros (prof A)) = beta F n m := by
  unfold zeros
  rw [av_swap]
  simp only [av_cut,av_const]

theorem empty_step (e : m+d=n) (A : Arr F n (m+1)) :
    av (fun x : V F n => ind (emptySpan (prof (add x A)))) ≤
    ind (emptySpan (prof A)) + (1/size F ^ d)*ind (Bad A) := by
  have q := size_pos F
  by_cases h : emptySpan (prof A)
  · rw [yes h]
    exact (av_bound (fun _ => ind_le_one _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_nonneg _)))
  rw [no h,zero_add]
  by_cases b : Bad A
  · rw [yes b,mul_one]
    obtain ⟨i,g⟩ := not_forall.mp h
    apply le_trans _ (extend_bound e (mt (prof_eq A i).mpr g))
    exact av_le fun x => ind_mono fun w => (tail_prof A x i).mp (w i.succ)
  rw [no b,mul_zero]
  apply av_bound
  intro x
  apply le_of_eq
  apply no
  intro g
  exact b (by simpa only [cut_zero] using (prof_eq _ _).mp (g 0))

theorem empty_bound (F : Type) [Field F] [Fintype F] (e : m+d=n) :
    av (fun A : Arr F n (m+1) => ind (emptySpan (prof A))) ≤
    (2/size F ^ d)*beta F n m := by
  induction m generalizing d with
  | zero =>
    have a := size_pos F
    apply le_trans _ (mul_nonneg (by positivity) (beta_nonneg F n 0))
    apply av_bound
    intro A
    exact le_of_eq (no fun h => bad_empty _ ((prof_eq _ _).mp (h 0)))
  | succ m ih =>
    have h : m+(d+1)=n := by omega
    rw [av_cons,av_swap]
    apply le_trans (av_le (empty_step h))
    rw [av_add,av_mul]
    have a := size_pos F
    have w : 0 ≤ 2 / size F ^ (d+1) := by positivity
    apply le_trans (add_le_add ( (ih h).trans (mul_le_mul_of_nonneg_left (beta_step F n m) w)) (le_refl ((1/size F ^ (d+1)) * beta F n (m+1))))
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (beta_nonneg _ _ _)
    rw [pow_succ]
    field_simp
    linarith [size_ge F]
