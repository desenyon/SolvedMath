module
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {α : Type} {r : ℕ} {A B H J : Set α} {F : Set (Set α)} {a b : α}

def Sparse (F : Set (Set α)) (r : ℕ) : Prop :=
  ∀ ⦃H⦄, H ∈ F → ∀ ⦃J⦄, J ∈ F → r ≤ (H ∩ J).ncard + 1 → H = J

def Good (F : Set (Set α)) (A : Set α) : Prop := ∀ ⦃H⦄, H ∈ F → ¬A ⊆ H

def move (A : Set α) (a b : α) := insert b (A \ {a})

theorem bad : ¬Good F A ↔ ∃ H ∈ F, A ⊆ H := by simp [Good]

variable [Finite α]

theorem Sparse.shared (s : Sparse F r) (h : H ∈ F) (j : J ∈ F)
    (u : A ⊆ H) (v : A ⊆ J) (t : r ≤ A.ncard + 1) : H = J :=
  s h j (t.trans (Nat.add_le_add_right (ncard_le_ncard (subset_inter u v)) _))

theorem Sparse.inside (s : Sparse F r) (h : H ∈ F) (j : J ∈ F)
    (u : A \ {a} ⊆ H) (v : A \ {a} ⊆ J) (t : A.ncard = r) : H = J := by
  apply s.shared h j u v
  by_cases e : a ∈ A
  · rw [ncard_sdiff_singleton_of_mem e]; omega
  rw [show A \ {a} = A by ext; simp; grind]
  omega

theorem Sparse.exit (s : Sparse F r) (h : H ∈ F) (u : A ⊆ H)
    (t : A.ncard = r) (o : b ∉ H) (a : α) : Good F (move A a b) := by
  intro J j v
  have e := s.inside h j (sdiff_subset.trans u) (insert_subset_iff.mp v).2 t
  exact o (e.symm ▸ (insert_subset_iff.mp v).1)

theorem Sparse.unique (s : Sparse F r) (t : A.ncard = r) (g : Good F A)
    (o : b ∉ A) {a' : α} (p : ¬ Good F (move A a b))
    (q : ¬ Good F (move A a' b)) : a = a' := by
  obtain ⟨H,h,u⟩ := bad.mp p
  obtain ⟨J,j,v⟩ := bad.mp q
  let D := (A \ {a}) \ {a'}
  have d : r ≤ (insert b D).ncard + 1 := by
    rw [ncard_insert_of_notMem (show b ∉ D from fun e => o e.1.1)]
    have z : A ⊆ insert a (insert a' D) := by
      intro x hx
      simp [D,hx]
      grind
    have := ncard_le_ncard z
    have := ncard_insert_le a (insert a' D)
    have := ncard_insert_le a' D
    omega
  have e := s.shared h j (A := insert b D) (by
    exact Subset.trans (insert_subset_insert sdiff_subset) u) (by
    apply Subset.trans _ v
    apply insert_subset_insert
    exact fun x hx => ⟨hx.1.1,hx.2⟩) d
  subst J
  by_contra n
  apply g h
  intro x hx
  by_cases y : x = a
  · exact v (Or.inr ⟨hx,show x ≠ a' by grind⟩)
  exact u (Or.inr ⟨hx,y⟩)
