module
public import E.Mix

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem joint_prod (p : I → Dist X) (g : I → X → ℝ) :
    avg (joint p) (fun x => ∏ i, g i (x i)) = ∏ i, avg (p i) (g i) := by
  simp only [avg,joint,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : I => X) (fun i x => (p i).wt x * g i x)).symm

omit [Fintype Y] [DecidableEq I] in
theorem ind_prod (x y : I → Y) :
    ind (x=y) = ∏ i, ind (x i = y i) := by
  by_cases h : x=y
  · simp [h]
  rw [no h]
  have t : ∃ i, x i ≠ y i := by by_contra! u;exact h (funext u)
  obtain ⟨i,e⟩ := t
  exact (prod_eq_zero (mem_univ i) (no e)).symm

theorem by_points (p : Dist X) (f : X → Y) (g : Y → ℝ) :
    avg p (fun x => g (f x)) = ∑ y, mass p f y * g y := by
  unfold mass pr
  simp only [← avg_rmul]
  rw [← avg_sum p univ (fun x y => ind (f x = y) * g y)]
  apply avg_eq
  intro x
  rw [sum_eq_single_of_mem (f x) (mem_univ _) (fun y _ h => by rw [no h.symm,zero_mul]),
    yes rfl,one_mul]

theorem push_joint (p : I → Dist X) (q : I → Dist Y) (f : I → X → Y)
    (h : ∀ i y, mass (p i) (f i) y = (q i).wt y) (g : (I → Y) → ℝ) :
    avg (joint p) (fun x => g (fun i => f i (x i))) = avg (joint q) g := by
  rw [by_points (joint p) (fun x i => f i (x i)) g,avg]
  apply sum_congr rfl
  intro y _
  congr 1
  unfold mass pr
  simp only [ind_prod]
  rw [joint_prod p (fun i a => ind (f i a = y i))]
  exact prod_congr rfl fun i _ => h _ _

theorem push_joint_two (p q r : I → Dist X) (f : I → X → X → X)
    (h : ∀ i y, avg (q i) (fun b => mass (p i) (fun a => f i a b) y) = (r i).wt y)
    (g : (I → X) → ℝ) :
    avg (joint q) (fun b => avg (joint p) (fun a => g (fun i => f i (a i) (b i)))) =
      avg (joint r) g := by
  have w (b : I → X) : avg (joint p) (fun a => g (fun i => f i (a i) (b i))) =
      ∑ y : I → X, (∏ i, mass (p i) (fun a => f i a (b i)) (y i)) * g y := by
    rw [by_points (joint p) (fun a i => f i (a i) (b i)) g]
    apply sum_congr rfl
    intro y _
    congr 1
    unfold mass pr
    simp only [ind_prod]
    exact joint_prod p (fun i a => ind (f i a (b i) = y i))
  simp only [w,avg_sum,avg_rmul]
  conv => rhs; unfold avg
  apply sum_congr rfl
  intro y _
  rw [joint_prod q (fun i b => mass (p i) (fun a => f i a b) (y i))]
  simp only [h,joint]

theorem mass_id (p : Dist X) (y : X) : mass p (fun x => x) y = p.wt y := by
  unfold mass pr avg
  simp [ind]

theorem block_sample (p : I → Dist X) (T : I → Prop) [DecidablePred T] (g : (I → X) → ℝ) :
    avg (joint p) g =
      avg (joint p) (fun a => avg (joint p) (fun b => g (fun i => if T i then b i else a i))) := by
  symm
  apply push_joint_two p p p (fun i b a => if T i then b else a)
  intro i y
  by_cases h : T i
  · simp only [ite_eq_left h,mass_id,avg_const]
  simp only [ite_eq_right h,mass,pr,avg_const]
  exact mass_id _ _

theorem sample_perm (p : I → Dist X) (e : Perm I) (g : (I → X) → ℝ) :
    avg (joint p) g =
      avg (joint (fun i => p (e i))) (fun x => g (fun i => x (e.symm i))) := by
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl X))
  intro x
  change (∏ i, (p (e i)).wt (x i)) * _ =
    (∏ i, (p i).wt (x (e.symm i))) * _
  rw [← Equiv.prod_comp e (fun i => (p i).wt (x (e.symm i)))]
  simp only [Equiv.symm_apply_apply]
  rfl

variable {R : Type} [CommRing R] [Fintype R]

theorem mass_sub (p : Dist R) (x y : R) :
    mass p (fun a => a-x) y = p.wt (y+x) := by
  have e : mass p (fun a => a-x) y = mass p (fun a => a) (y+x) :=
    pr_eq p fun _ => sub_eq_iff_eq_add
  rw [e,mass_id]
