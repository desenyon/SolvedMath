module
public import Higher.Degree
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Higher
open Finset
variable {A M : Type} [Fintype M] [DecidableEq M]

def stat (y : M → A) : Mass A := fun f => ∑ i, f (y i)

def symm (s : Finset M) (F : M → A → ℤ) (y : M → A) : ℤ :=
  ∑ π : Equiv.Perm M, ∏ i ∈ s, F i (y (π i))

def merge (F : M → A → ℤ) (g : A → ℤ) (j i : M) (a : A) : ℤ :=
  (if j = i then g a else 1) * F i a

theorem extra (s : Finset M) (F : M → A → ℤ) (y : M → A) (g : A → ℤ)
    {i j : M} (hi : i ∉ s) (hj : j ∉ s) :
    (∑ π : Equiv.Perm M, g (y (π i)) * ∏ k ∈ s, F k (y (π k))) =
    ∑ π : Equiv.Perm M, g (y (π j)) * ∏ k ∈ s, F k (y (π k)) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
    (fun π : Equiv.Perm M => g (y (π i)) * ∏ k ∈ s, F k (y (π k)))]
  apply sum_congr rfl
  intro π _
  have e : Equiv.mulRight (Equiv.swap i j) π = π * Equiv.swap i j := rfl
  simp only [e,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)]

theorem recursion (s : Finset M) (F : M → A → ℤ) (y : M → A)
    {i : M} (hi : i ∉ s) :
    ((Fintype.card M - s.card : ℕ) : ℤ) * symm (insert i s) F y =
    stat y (F i) * symm s F y - ∑ j ∈ s, symm s (merge F (F i) j) y := by
  let u (j : M) := ∑ π : Equiv.Perm M, F i (y (π j)) * ∏ k ∈ s, F k (y (π k))
  have hu : ∑ j, u j = stat y (F i) * symm s F y := by
    unfold u symm
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro π _
    rw [← sum_mul,Equiv.sum_comp π (fun j => F i (y j))]
    rfl
  have ha : ∑ j ∈ s, u j = ∑ j ∈ s, symm s (merge F (F i) j) y := by
    apply sum_congr rfl
    intro j hj
    simp only [u,symm,merge,prod_mul_distrib,prod_ite_eq,hj,ite_true]
  have hb : ∑ j ∈ sᶜ, u j = ((Fintype.card M - s.card : ℕ) : ℤ) * symm (insert i s) F y := by
    rw [sum_congr (s₂:=sᶜ) (g:=fun _ => u i) rfl (fun j hj =>
      extra s F y (F i) (mem_compl.mp hj) hi)]
    simp [u,card_compl,symm,prod_insert hi]
  rw [← hb,← hu,← ha,← sum_add_sum_compl s u,add_sub_cancel_left]

/-- Counting unrestricted extensions of a partial permutation supplies the factorial. -/
theorem symm_poly (s : Finset M) (F : M → A → ℤ) :
    ∃ p : Mass A → ℤ, Low s.card p ∧ ∀ y : M → A,
      symm s F y = ((Fintype.card M - s.card).factorial : ℤ) * p (stat y) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨fun _ => 1,.const _ _,fun y => ?_⟩
    simp [symm,Fintype.card_perm]
  | @insert i s hi ih =>
    obtain ⟨p,hp,ep⟩ := ih F
    choose q hq eq using (fun j => ih (merge F (F i) j))
    refine ⟨fun x => x (F i) * p x - ∑ j ∈ s, q j x,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact (hp.step _).sub (Low.sum s q (fun j _ => (hq j).raise))
    intro y
    have hc := card_le_univ (insert i s)
    rw [card_insert_of_notMem hi] at hc ⊢
    have hpos : 0 < Fintype.card M - s.card := by omega
    apply mul_left_cancel₀ (show ((Fintype.card M-s.card : ℕ) : ℤ) ≠ 0 by
      exact_mod_cast hpos.ne')
    rw [recursion s F y hi,ep]
    simp only [eq,← mul_sum]
    have hf : (Fintype.card M - s.card).factorial =
        (Fintype.card M - s.card) * (Fintype.card M - (s.card+1)).factorial := by
      conv => lhs;arg 1;rw [show Fintype.card M - s.card =
        Fintype.card M - (s.card+1) + 1 by omega]
      rw [Nat.factorial_succ,show Fintype.card M - (s.card+1) + 1 =
        Fintype.card M - s.card by omega]
    rw [hf,Nat.cast_mul]
    ring

end Higher
