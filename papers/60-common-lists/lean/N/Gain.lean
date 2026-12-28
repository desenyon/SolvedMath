module
public import N.Exchange
public import N.Convex
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Paint
open Finset
variable {ι α : Type} [DecidableEq ι]

def rotate (p : State ι α) (i : ι) (f : Equiv.Perm α) :=
  Function.update p i (p i ∘ f)

variable [Fintype ι] {p : State ι α} {i : ι} {f : Equiv.Perm α}
    {d : ι → ℕ} {l : α → ℕ → ℕ}

def color (l : α → ℕ → ℕ) (p : State ι α) (x : α) := l x (level p x)

theorem balance (p : State ι α) (i : ι) (f : Equiv.Perm α) (x : α) :
    level (rotate p i f) x + p i x = level p x + p i (f x) := by
  have he : ∑ j ∈ univ.erase i, rotate p i f j x = ∑ j ∈ univ.erase i, p j x :=
    sum_congr rfl fun j hj => by simp [rotate,(mem_erase.mp hj).1]
  unfold level
  rw [← sum_erase_add _ (fun j => rotate p i f j x) (mem_univ i),
      ← sum_erase_add _ (fun j => p j x) (mem_univ i), he]
  simp only [rotate,Function.update_self,Function.comp_apply]
  omega

variable [Fintype α]

theorem conserve (w : α → ℕ) (same : ∀ x, w (f x) = w x) (p : State ι α) (i : ι) :
    ∑ x, w x * level (rotate p i f) x = ∑ x, w x * level p x := by
  have he : ∑ x, w x * p i (f x) = ∑ x, w x * p i x := by
    simpa only [same] using Equiv.sum_comp f (fun x => w x * p i x)
  apply Nat.add_right_cancel (m := ∑ x, w x * p i x)
  conv => rhs; rw [← he]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← mul_add, ← mul_add,balance]

theorem gain {k : ℕ} {s : Set α} {a : α → α → Prop}
    (inc : ∀ x u v, u < v → v ≤ ∑ j, d j → l x u < l x v)
    (hp : Fits d p) (hq : Fits d (rotate p i f))
    (m : Move (arc (p i) (color l p) k a) s f) :
    energy l p < energy l (rotate p i f) := by
  classical
  let q := rotate p i f
  let w := fun x => 2 * color l p x
  have eq (x : α) : w (f x) = w x := by
    by_cases hx : x ∈ s
    · exact congrArg (2 * ·) ((m.edge x hx).2.1.1.trans (m.edge x hx).2.1.2.symm)
    rw [m.fixed x hx]
  have strict (x : α) (ne : level q x ≠ level p x) :
      area (l x) (level p x) + w x * level q x <
      area (l x) (level q x) + w x * level p x :=
    tangent (inc x) (limit hp x) (limit hq x) ne
  have he : energy l p + ∑ x, w x * level q x <
      energy l q + ∑ x, w x * level p x := by
    unfold energy
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum
    · intro x _
      by_cases e : level q x = level p x
      · rw [e]
      exact (strict x e).le
    obtain ⟨x,hx⟩ := m.some
    refine ⟨x,mem_univ x,strict x ?_⟩
    have b : level q x + p i x = level p x + p i (f x) := balance p i f x
    have := (m.edge x hx).1
    omega
  rw [show (∑ x, w x * level q x) = _ from conserve w eq p i] at he
  exact Nat.lt_of_add_lt_add_right he

end Paint
