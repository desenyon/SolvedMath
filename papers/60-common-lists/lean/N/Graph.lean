module
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Paint
open Set
variable {α : Type} [Fintype α]

def Live (R : α → α → Prop) (s : Set α) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∃ y ∈ s, R x y

structure Move (R : α → α → Prop) (s : Set α) (f : Equiv.Perm α) : Prop where
  some : s.Nonempty
  fixed : ∀ y ∉ s, f y = y
  inside : ∀ y ∈ s, f y ∈ s
  edge : ∀ y ∈ s, R (f y) y
  unique : ∀ y ∈ s, ∀ z ∈ s, R (f y) z → z = y

theorem live_move {R : α → α → Prop} (irr : ∀ x, ¬R x x)
    (exists_live : ∃ t, Live R t) : ∃ s f, Move R s f := by
  classical
  obtain ⟨s, hs⟩ := (Set.toFinite {t | Live R t}).exists_minimal exists_live
  have hl : Live R s := hs.1
  have pred (y : s) : ∃ x : s, R x y ∧ ∀ z ∈ s, R x z → z = y.val := by
    by_contra hp
    have smaller : Live R (s \ {y.val}) := by
      constructor
      · obtain ⟨z,hz,h⟩ := hl.2 y y.property
        exact ⟨z,hz,fun he => irr y (by rwa [show z = y.val from he] at h)⟩
      intro a ha
      by_contra h
      have only (z : α) (hz : z ∈ s) (hr : R a z) : z = y.val :=
        Classical.byContradiction fun ne => h ⟨z,⟨hz,ne⟩,hr⟩
      obtain ⟨z,hz,hr⟩ := hl.2 a ha.1
      exact hp ⟨⟨a,ha.1⟩, (only z hz hr) ▸ hr, only⟩
    exact (sdiff_singleton_ssubset.mpr y.property).2 (hs.2 smaller sdiff_subset)
  choose g hg using pred
  have inj : Function.Injective g := by
    intro y z h
    apply Subtype.ext
    exact (hg z).2 y y.property (by rw [← h]; exact (hg y).1)
  let e : Equiv.Perm s := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  refine ⟨s, Equiv.Perm.ofSubtype e, hl.1, fun _ hy =>
    Equiv.Perm.ofSubtype_apply_of_not_mem e hy, ?_, ?_, ?_⟩
  · intro y hy
    rw [Equiv.Perm.ofSubtype_apply_of_mem e hy]
    exact (e ⟨y,hy⟩).property
  · intro y hy
    rw [Equiv.Perm.ofSubtype_apply_of_mem e hy]
    exact (hg ⟨y,hy⟩).1
  · intro y hy
    rw [Equiv.Perm.ofSubtype_apply_of_mem e hy]
    exact (hg ⟨y,hy⟩).2

end Paint
