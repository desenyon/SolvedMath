module
public import N.Repair
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

abbrev Grid (k r : ℕ) := Fin k × Fin r
variable {k r : ℕ}
abbrev Board (k r : ℕ) := Fin k → Set (Grid k r)

structure Full (U : Board k r) : Prop where
  size : ∀ i, (U i).ncard = r
  apart : ∀ ⦃i j⦄, i ≠ j → Disjoint (U i) (U j)
  cover : ∀ x, ∃ i, x ∈ U i

theorem start (k r : ℕ) : ∃ U : Board k r, Full U := by
  refine ⟨fun i => {i} ×ˢ univ,⟨fun i => ?_,?_,fun x => ⟨x.1,rfl,mem_univ _⟩⟩⟩
  · simp [ncard_prod,ncard_univ]
  intro i j ne
  exact disjoint_left.mpr fun _ a b => ne ((show _ = i from a.1).symm.trans b.1)

variable {U : Board k r} {F G : Set (Set (Grid k r))}

theorem Full.find (u : Full U) {H : Set (Grid k r)} (cap : H.ncard + k ≤ k*r)
    (i : Fin k) (hi : U i ⊆ H) : ∃ j, 2 ≤ (U j \ H).ncard := by
  by_contra! f
  choose c hc using u.cover
  have sub (x) (hx : x ∈ Hᶜ) : c x ∈ (univ : Set (Fin k)) \ {i} := by
    refine ⟨mem_univ _,?_⟩
    intro e
    exact hx (hi ((mem_singleton_iff.mp e) ▸ hc x))
  have inj : InjOn c Hᶜ := by
    intro x hx y hy eq
    exact (ncard_le_one_iff).mp (Nat.le_of_lt_succ (f (c y))) ⟨eq ▸ hc x,hx⟩ ⟨hc y,hy⟩
  have z := ncard_le_ncard_of_injOn c sub inj
  rw [ncard_sdiff_singleton_of_mem (mem_univ i),ncard_univ,Nat.card_fin] at z
  have e := ncard_add_ncard_compl H
  simp only [Grid,Nat.card_prod,Nat.card_fin] at e
  have := i.isLt
  omega

theorem Full.permute (u : Full U) (p : Equiv.Perm (Grid k r)) :
    Full (fun i => p ⁻¹' U i) := by
  refine ⟨fun i => ?_,fun _ _ n => Disjoint.preimage _ (u.apart n),fun x => u.cover (p x)⟩
  rw [ncard_preimage_of_injective_subset_range p.injective
    (by rw [range_eq_univ.mpr p.surjective]; exact subset_univ _),u.size]

variable {α : Type} [DecidableEq α] {a b : α} {A : Set α}

theorem swapped (x : a ∈ A) (y : b ∉ A) :
    Equiv.swap a b ⁻¹' A = move A a b := by
  ext z
  by_cases u : z = a
  · subst z
    simp [move,y,show a ≠ b from fun e => y (e ▸ x)]
  by_cases v : z = b
  · subst z
    simp [move,x]
  simp [move,Equiv.swap_apply_of_ne_of_ne u v,u,v]

theorem unchanged (x : a ∉ A) (y : b ∉ A) :
    Equiv.swap a b ⁻¹' A = A := by
  ext z
  by_cases u : z = a
  · subst z
    simp [x,y]
  by_cases v : z = b
  · subst z
    simp [x,y]
  simp [Equiv.swap_apply_of_ne_of_ne u v]
