module
public import Higher.Symmetry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Higher
open Finset

def bit (a : Bool) : ℤ := if a then 1 else 0

def mon {V : Type} (s : Finset V) (x : V → Bool) : ℤ := ∏ i ∈ s, bit (x i)

abbrev Coeff (V : Type) := Finset V → ℤ

def Bounded {V : Type} (d : ℕ) (c : Coeff V) := ∀ s, d < s.card → c s = 0

def val {V : Type} [Fintype V] [DecidableEq V] (c : Coeff V) (x : V → Bool) :=
  ∑ s, c s * mon s x

variable {M V A : Type} [Fintype M] [DecidableEq M] [DecidableEq V]

omit [Fintype M] [DecidableEq V] in
theorem mon_slots (u : V → M) (g : V → A → Bool) (s : Finset V) (y : M → A) :
    mon s (fun i => g i (y (u i))) =
    ∏ j ∈ s.image u, ∏ i ∈ s with u i = j, bit (g i (y j)) := by
  rw [mon,← prod_fiberwise_of_maps_to (t:=s.image u) (g:=u) (fun i hi => mem_image_of_mem u hi)]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

omit [DecidableEq V] in
theorem mon_symm (u : V → M) (g : V → A → Bool) (s : Finset V) :
    ∃ p : Mass A → ℤ, Low s.card p ∧ ∀ y : M → A,
    (∑ π : Equiv.Perm M, mon s (fun i => g i (y (π (u i))))) = p (stat y) := by
  let F (j : M) (a : A) := ∏ i ∈ s with u i = j, bit (g i a)
  obtain ⟨p,hp,he⟩ := symm_poly (s.image u) F
  refine ⟨_, (hp.mono card_image_le).scale ((Fintype.card M-(s.image u).card).factorial : ℤ),?_⟩
  intro y
  rw [← he]
  exact sum_congr rfl fun π _ => mon_slots u g s (fun k => y (π k))

variable [Fintype V] {D : ℕ} {c : Coeff V}

theorem word_poly (u : V → M) (g : V → A → Bool) (hc : Bounded D c) :
    ∃ p : Mass A → ℤ, Low D p ∧ ∀ y : M → A,
    (∑ π : Equiv.Perm M, val c (fun i => g i (y (π (u i))))) = p (stat y) := by
  choose p hp ep using mon_symm u g
  refine ⟨_,Low.sum univ (fun s x => c s * p s x) ?_,?_⟩
  · intro s _
    rcases le_or_gt s.card D with h|h
    · exact ((hp s).mono h).scale _
    simp only [hc s h,zero_mul]
    exact .const _ _
  intro y
  unfold val
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,ep]

end Higher
