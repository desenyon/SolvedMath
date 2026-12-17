import CubeSplit

/-! A dyadic estimate for the classical internal-edge problem.
The extra minimum term makes the induction work off powers of two. -/
open Finset
namespace Frankl.Cube

def Fits (n e k : ℕ) : Prop := 2 * e + min n (2^k - n) ≤ k*n

theorem combine_ordered {a b p q k c : ℕ} (le : a ≤ b) (t : a+b ≤ 2^k)
    (cross : c ≤ a) (l : ∀ j : ℕ, a ≤ 2^j → Fits a p j)
    (r : ∀ j : ℕ, b ≤ 2^j → Fits b q j) : Fits (a+b) (p+q+c) k := by
  cases k with
  | zero =>
    have m := l 0 (by omega)
    have n := r 0 (by omega)
    simp only [Fits,pow_zero,zero_mul] at *
    omega
  | succ k =>
    rw [pow_succ] at t
    have small := l k (by omega)
    unfold Fits at small ⊢
    rw [pow_succ,add_mul,mul_add k a b,one_mul]
    by_cases h : b ≤ 2^k
    · have d := r k h
      unfold Fits at d
      omega
    have d := r (k+1) (by rw [pow_succ];omega)
    rw [Fits,pow_succ,add_mul,one_mul] at d
    omega

theorem combine {a b p q k c : ℕ} (t : a+b ≤ 2^k) (cross : c ≤ min a b)
    (l : ∀ j : ℕ, a ≤ 2^j → Fits a p j)
    (r : ∀ j : ℕ, b ≤ 2^j → Fits b q j) : Fits (a+b) (p+q+c) k := by
  rcases le_total a b with h|h
  · exact combine_ordered h t (cross.trans (min_le_left _ _)) l r
  rw [add_comm a b,add_comm p q]
  exact combine_ordered h (by rwa [add_comm]) (cross.trans (min_le_right _ _)) r l

variable {V X : Type} [DecidableEq V] {r : X → Finset V}

theorem cube (inj : Function.Injective r) (D : Finset V) (s : Finset X) (k : ℕ)
    (h : s.card ≤ 2^k) : Fits s.card (edges r s D) k := by
  induction D using Finset.induction_on generalizing s k with
  | empty =>
    simp only [Fits,edges,sum_empty,mul_zero,zero_add]
    cases k with
    | zero => simp only [pow_zero,zero_mul] at *;omega
    | succ k => rw [add_mul,one_mul];omega
  | @insert x D hx ih =>
    rw [split_edges r s hx,← parts r s x]
    apply combine _ (cross inj s x) (ih _) (ih _)
    rwa [parts]

theorem count (inj : Function.Injective r) (D : Finset V) (s : Finset X) (k : ℕ)
    (h : s.card ≤ 2^k) : 2 * edges r s D ≤ k * s.card :=
  (Nat.le_add_right _ _).trans (cube inj D s k h)
end Frankl.Cube
