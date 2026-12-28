module
public import E.Fiber

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

variable {n m : ℕ} {X F : Type} [Fintype X]

theorem split_avg (p : Fin (n+1) → Dist X) (f : V X (n+1) → ℝ) :
    avg (joint p) f = avg (joint (fun i => p i.succ)) (fun A =>
      avg (p 0) fun x => f (add x A)) := by
  rw [avg_comm]
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)),Fintype.sum_prod_type]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro A _
  change (∏ i, (p i).wt (add x A i)) * f (add x A) = _
  rw [Fin.prod_univ_succ,mul_assoc]
  simp only [add_zero,add_succ,joint]

theorem perm_avg (p : Fin n → Dist X) (e : Perm (Fin n)) (f : V X n → ℝ) :
    avg (joint p) (fun A => f (fun i => A (e i))) =
      avg (joint (fun i => p (e i))) f := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl X))
  intro A
  change (∏ i, (p i).wt (A i)) * _ = (∏ i, (p (e i)).wt (A (e i))) * _
  rw [Equiv.prod_comp e (fun i => (p i).wt (A i))]
  rfl

variable [Fintype F]
abbrev Laws (F : Type) [Fintype F] (n m : ℕ) := Arr (Dist F) n m

def entries (L : Laws F n m) := joint (fun j => joint (L j))
def rest (L : Laws F n (m+1)) : Laws F n m := fun j => L j.succ

theorem split_entries (L : Laws F n (m+1)) (f : Arr F n (m+1) → ℝ) :
    avg (entries L) f =
      avg (entries (rest L)) (fun A => avg (joint (L 0)) fun x => f (add x A)) :=
  split_avg _ _

theorem transpose_avg (L : Laws F n m) (f : Arr F m n → ℝ) :
    avg (entries L) (fun A => f (tr A)) = avg (entries (tr L)) f := by
  let e : Arr F n m ≃ Arr F m n := ⟨tr,tr,fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro A
  exact congrArg (· * f (tr A)) (prod_comm (s:=univ) (t:=univ) (f:=fun j i => (L j i).wt (A j i)))

variable [Field F]

theorem avg_diff (p q : Fin m → Dist F) (f : V F m → ℝ) :
    avg (joint q) (fun y => avg (joint p) fun x => f (x-y)) =
      avg (joint (fun i => diff (p i) (q i))) f := by
  have h (y : V F m) :
      avg (joint p) (fun x => f (x-y)) = ∑ z, (joint p).wt (z+y) * f z := by
    rw [avg,← Equiv.sum_comp (Equiv.addRight y)]
    simp
  simp only [h,avg_sum,avg_rmul]
  rw [avg]
  apply sum_congr rfl
  intro z _
  congr 1
  simp only [joint,diff,avg,Pi.add_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : Fin m => F)
    (fun i y => (q i).wt y * (p i).wt (z i + y))).symm

def merge (e : Perm (Fin (n+2))) (A : Arr F (n+2) m) : Arr F (n+1) m :=
  tr (add (tr A (e 0) - tr A (e (Fin.succ 0))) (fun i => tr A (e i.succ.succ)))

def mergeL (e : Perm (Fin (n+2))) (L : Laws F (n+2) m) : Laws F (n+1) m :=
  tr (add (fun j => diff (tr L (e 0) j) (tr L (e (Fin.succ 0)) j))
    (fun i => tr L (e i.succ.succ)))

def Valid (M : Mix F) (L : Laws F n m) := ∀ j i, Allowed M (L j i)

theorem rest_valid {M : Mix F} {L : Laws F n (m+1)} (h : Valid M L) : Valid M (rest L) :=
  fun j => h j.succ

theorem merge_valid {M : Mix F} (e : Perm (Fin (n+2))) {L : Laws F (n+2) m}
    (h : Valid M L) : Valid M (mergeL e L) := by
  intro j i
  cases i using Fin.cases with
  | zero => exact diff_allowed M (h j (e 0)) _
  | succ i => simpa only [mergeL,tr,add_succ] using h j (e i.succ.succ)

theorem merge_avg (e : Perm (Fin (n+2))) (L : Laws F (n+2) m)
    (f : Arr F (n+1) m → ℝ) :
    avg (entries L) (fun A => f (merge e A)) = avg (entries (mergeL e L)) f := by
  let g (B : Arr F m (n+2)) := f (tr (add (B 0 - B (Fin.succ 0)) (fun i => B i.succ.succ)))
  refine (transpose_avg L (fun B => g (fun i => B (e i)))).trans ?_
  let T := fun i => tr L (e i)
  change avg (joint (fun i => joint (tr L i))) (fun B => g (fun i => B (e i))) = _
  rw [perm_avg]
  change avg (entries T) g = _
  let U := add (fun j => diff (T 0 j) (T (Fin.succ 0) j)) (fun i : Fin n => T i.succ.succ)
  refine Eq.trans ?_ (transpose_avg U f)
  rw [split_entries T,split_entries U]
  rw [split_entries (rest T)]
  have hr : rest U = rest (rest T) := by
    funext i
    simp [rest,U]
  rw [hr]
  apply avg_eq
  intro A
  simp only [g,U,add_zero,add_succ]
  exact avg_diff (T 0) (T (Fin.succ 0)) (fun z => f (tr (add z A)))
