module
public import E.Coin

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

def push (p : Dist X) (f : X → Y) : Dist Y where
  wt y := avg p fun x => ind (f x=y)
  pos _ := avg_nonneg _ fun _ => ind_nonneg _
  total := by
    rw [← avg_sum p univ (fun x y => ind (f x=y))]
    simp [ind]

theorem push_avg (p : Dist X) (f : X → Y) (g : Y → ℝ) :
    avg (push p f) g = avg p (fun x => g (f x)) := by
  change ∑ y, avg p (fun x => ind (f x=y))*g y = _
  simp only [← avg_rmul]
  rw [← avg_sum p univ (fun x y => ind (f x=y)*g y)]
  simp [ind]

def both (p : Dist X) (q : Dist Y) : Dist (X × Y) where
  wt z := p.wt z.1*q.wt z.2
  pos _ := mul_nonneg (p.pos _) (q.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum,q.total,p.total]

theorem both_avg (p : Dist X) (q : Dist Y) (f : X × Y → ℝ) :
    avg (both p q) f = avg p (fun x => avg q (fun y => f (x,y))) := by
  simp only [avg,both,Fintype.sum_prod_type,mul_assoc,mul_sum]

theorem dist_ext {p q : Dist X} (h : ∀ f, avg p f = avg q f) : p = q := by
  have t : p.wt = q.wt := by
    funext x
    simpa [avg,ind] using h (fun y => ind (x=y))
  cases p; cases q; simp_all

variable [DecidableEq I]

theorem avg_prod (p : I → Dist X) (g : I → X → ℝ) :
    avg (joint p) (fun x => ∏ i, g i (x i)) = ∏ i, avg (p i) (g i) := by
  unfold avg
  rw [Fintype.prod_sum (κ:=fun _ : I => X) (fun i x => (p i).wt x * g i x)]
  simp [prod_mul_distrib,joint]

theorem push_joint (p : I → Dist X) (g : I → X → Y) :
    push (joint p) (fun x i => g i (x i)) = joint (fun i => push (p i) (g i)) := by
  have e (x : I → X) (y : I → Y) :
      ind ((fun i => g i (x i))=y) = ∏ i, ind (g i (x i)=y i) := by
    by_cases t : (fun i => g i (x i))=y
    · subst y; simp [ind]
    rw [no t]
    have b : ∃ i, g i (x i) ≠ y i := by
      by_contra! a
      exact t (funext a)
    obtain ⟨i,hi⟩ := b
    exact (prod_eq_zero (mem_univ i) (no hi)).symm
  apply dist_ext
  intro f
  unfold avg
  apply sum_congr rfl
  intro y _
  congr 1
  change avg (joint p) (fun x => ind ((fun i => g i (x i))=y)) = _
  simp only [e]
  exact avg_prod p (fun i a => ind (g i a=y i))

theorem push_joint_avg (p : I → Dist X) (g : I → X → Y) (f : (I → Y) → ℝ) :
    avg (joint p) (fun x => f (fun i => g i (x i))) =
      avg (joint (fun i => push (p i) (g i))) f := by
  rw [← push_joint,push_avg]

theorem zip_joint (p : I → Dist X) (q : I → Dist Y) (f : I → X × Y → Z)
    (g : (I → Z) → ℝ) :
    avg (joint p) (fun x => avg (joint q) (fun y => g (fun i => f i (x i,y i)))) =
      avg (joint (fun i => push (both (p i) (q i)) (f i))) g := by
  rw [← push_joint_avg,← both_avg (joint p) (joint q)
    (fun z => g (fun i => f i (z.1 i,z.2 i)))]
  let a : ((I → X) × (I → Y)) ≃ (I → X × Y) :=
    ⟨fun z i => (z.1 i,z.2 i),fun u => (fun i => (u i).1,fun i => (u i).2),
    fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv a
  intro z
  simp only [a,both,joint,Equiv.coe_fn_mk,prod_mul_distrib]
