module
public import E.Mean
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

structure Dist (X : Type) [Fintype X] where
  wt : X → ℝ
  pos : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] (p : Dist X)

def avg (p : Dist X) (f : X → ℝ) := ∑ x, p.wt x * f x

def pr (p : Dist X) (A : X → Prop) := avg p (fun x => ind (A x))

theorem avg_eq {f g : X → ℝ} (h : ∀ x, f x = g x) : avg p f = avg p g :=
  congrArg _ (funext h)
theorem avg_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos x)
theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg p f :=
  sum_nonneg fun x _ => mul_nonneg (p.pos x) (h x)
@[simp] theorem avg_const (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg,← sum_mul,p.total,one_mul]
theorem avg_bound {c : ℝ} {f : X → ℝ} (h : ∀ x, f x ≤ c) : avg p f ≤ c :=
  (avg_le p (g:=fun _ => c) h).trans_eq (avg_const p c)
theorem pr_nonneg (A : X → Prop) : 0 ≤ pr p A := avg_nonneg p (fun _ => ind_nonneg _)
theorem pr_le (A : X → Prop) : pr p A ≤ 1 := avg_bound p (fun _ => ind_le_one _)
theorem pr_mono {A B : X → Prop} (h : ∀ x, A x → B x) : pr p A ≤ pr p B :=
  avg_le p fun x => ind_mono (h x)
theorem avg_add (f g : X → ℝ) : avg p (fun x => f x+g x) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem avg_sub (f g : X → ℝ) : avg p (fun x => f x-g x) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem avg_mul (c : ℝ) (f : X → ℝ) : avg p (fun x => c*f x) = c*avg p f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem avg_rmul (f : X → ℝ) (c : ℝ) : avg p (fun x => f x*c) = avg p f*c := by
  simp only [avg,← mul_assoc,sum_mul]

theorem avg_sum {J : Type} (s : Finset J) (f : X → J → ℝ) :
    avg p (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg p (fun x => f x i) := by
  unfold avg
  simp only [mul_sum]
  exact sum_comm

theorem avg_comm (q : Dist Y) (f : X → Y → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq I]

def joint (l : I → Dist X) : Dist (I → X) where
  wt x := ∏ i, (l i).wt (x i)
  pos _ := prod_nonneg fun _ _ => Dist.pos _ _
  total := by
    rw [← Fintype.prod_sum (κ:=fun _ : I => X) (fun i => (l i).wt)]
    simp [Dist.total]
