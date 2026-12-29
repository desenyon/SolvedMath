module
public import P.Fuse

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {X I : Type} [Fintype I] [Fintype X] [DecidableEq I]

def renew (i : I) (x : I → X) (y : X) := Function.update x i y

omit [Fintype I] [Fintype X] in
theorem exchange_back (i : I) (x : I → X) (y : X) :
    (renew i (renew i x y) (x i), renew i x y i) = (x,y) := by
  simp [renew]

theorem refresh (d : I → Dist X) (i : I) (f : (I → X) → ℝ) :
    avg (joint d) f = avg (joint d) (fun x => avg (d i) (fun y => f (renew i x y))) := by
  let e : ((I → X) × X) ≃ ((I → X) × X) :=
    ⟨fun z => (renew i z.1 z.2,z.1 i),fun z => (renew i z.1 z.2,z.1 i),
      fun z => exchange_back _ _ _,fun z => exchange_back _ _ _⟩
  have a : avg (joint d) f = avg (both (joint d) (d i)) (fun z => f z.1) := by
    rw [both_avg];simp
  rw [a,← both_avg (joint d) (d i) (fun z => f (renew i z.1 z.2))]
  apply Fintype.sum_equiv e
  rintro ⟨x,y⟩
  change ((∏ j, (d j).wt (x j))*(d i).wt y)*f x =
    ((∏ j, (d j).wt (renew i x y j))*(d i).wt (x i))*f (renew i (renew i x y) (x i))
  have h : ∏ j ∈ univ.erase i, (d j).wt (renew i x y j) =
      ∏ j ∈ univ.erase i, (d j).wt (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [renew,update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ
    (fun j => (d j).wt (renew i x y j)) (mem_univ i),h]
  simp only [renew,update_self,update_idem,update_eq_self]
  ring

theorem product_puncture (d : I → Dist X) (i : I) (g : X → ℝ) :
    avg (joint d) (fun x => ∏ j ∈ univ.erase i, g (x j)) =
      ∏ j ∈ univ.erase i, avg (d j) g := by
  let h (j : I) (t : X) := if j=i then (1:ℝ) else g t
  have a (x : I → X) : ∏ j, h j (x j) = ∏ j ∈ univ.erase i, g (x j) := by
    rw [← mul_prod_erase univ _ (mem_univ i),show h i (x i)=1 by simp [h],one_mul]
    exact prod_congr rfl fun j b => ite_eq_right (mem_erase.mp b).1
  have z := avg_prod d h
  simp only [a] at z
  rw [z,← mul_prod_erase univ _ (mem_univ i),show h i = fun _ => (1:ℝ) by simp [h],
    avg_const,one_mul]
  exact prod_congr rfl fun j b => avg_eq _ fun t => ite_eq_right (mem_erase.mp b).1
