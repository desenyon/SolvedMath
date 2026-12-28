module
public import E.Base

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def size (X : Type) [Fintype X] : ℝ := Fintype.card X

theorem size_pos (X : Type) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size
  exact_mod_cast Fintype.card_pos (α:=X)

def av (f : X → ℝ) : ℝ := (∑ x, f x) / size X

def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem yes {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
@[simp] theorem no {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind,h]
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases p : P
  · rw [yes p,yes (h p)]
  rw [no p]
  exact ind_nonneg _

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases p : P <;> simp [p,ind]

theorem av_eq {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)

theorem av_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem av_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

@[simp] theorem av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  unfold av
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (size_pos X).ne'

theorem av_bound [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    av f ≤ c := (av_le (g:=fun _ => c) h).trans_eq (av_const _)

theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  rw [av,sum_add_distrib,add_div]; rfl

theorem av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  rw [av,sum_sub_distrib,sub_div]; rfl

theorem av_mul (c : ℝ) (f : X → ℝ) : av (fun x => c*f x) = c*av f := by
  rw [av,← mul_sum,mul_div_assoc]; rfl

theorem av_rmul (f : X → ℝ) (c : ℝ) : av (fun x => f x*c) = av f*c := by
  unfold av
  rw [← sum_mul]; ring

theorem av_div (f : X → ℝ) (c : ℝ) : av (fun x => f x/c) = av f/c := by
  simp only [div_eq_mul_inv,av_rmul]

theorem av_swap (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm];ring

theorem av_prod (f : X × Y → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  unfold av size
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul]
  ring

theorem av_via (e : X ≃ Y) (f : Y → ℝ) : av f = av (fun x => f (e x)) := by
  unfold av size
  rw [e.sum_comp,Fintype.card_congr e]

theorem av_cons (f : (Fin (n+1) → X) → ℝ) :
    av f = av (fun x => av (fun A : Fin n → X => f (add x A))) := by
  rw [av_via (Fin.consEquiv (fun _ : Fin (n+1) => X)),av_prod]
  rfl

theorem av_perm [DecidableEq X] (e : Perm X) (f : (X → Y) → ℝ) :
    av f = av (fun x : X → Y => f (fun i => x (e i))) := av_via (e.symm.arrowCongr (Equiv.refl Y)) f

theorem av_count (P : X → Prop) [DecidablePred P] :
    av (fun x => ind (P x)) = ((univ.filter P).card : ℝ) / size X := by
  unfold av
  congr 1
  simp only [← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h,ind]

theorem av_one (x : X) : av (fun y => ind (y=x)) = 1 / size X := by
  simp [av,ind]

variable (F : Type) [Field F] [Fintype F]

def beta (n m : ℕ) := av (fun A : Arr F n m => ind (Bad A))
theorem beta_nonneg (n m : ℕ) : 0 ≤ beta F n m := av_nonneg fun _ => ind_nonneg _
theorem beta_le (n m : ℕ) : beta F n m ≤ 1 := av_bound fun _ => ind_le_one _

theorem beta_step (n m : ℕ) : beta F n m ≤ beta F n (m+1) := by
  unfold beta
  rw [av_cons (n:=m)]
  apply le_trans (le_of_eq (av_const (X:=V F n) _).symm)
  exact av_le fun x => av_le fun A => ind_mono fun h => h.cons x
