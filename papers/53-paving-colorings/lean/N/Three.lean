module
public import N.Flat

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical
variable {α : Type} [Finite α] {r : ℕ} {A B Q : Set α} {F : Set (Set α)}

theorem tight {U : α → α → Prop} (t : A.ncard = r) (w : B.ncard = r)
    (v : Q ⊆ B) (p : ∀ a ∈ A, ∃ b ∈ Q, U a b)
    (u : ∀ b ∈ Q, ∀ a ∈ A, ∀ c ∈ A, U a b → U c b → a = c) :
    Q.ncard = r ∧ ∀ a ∈ A, {b ∈ Q | U a b}.ncard ≤ 1 := by
  choose! f hf hg using p
  have inj : InjOn f A := by
    intro x hx y hy e
    exact u (f y) (hf y hy) x hx y hy (e ▸ hg x hx) (hg y hy)
  have q := ncard_le_ncard_of_injOn f hf inj
  have q' := ncard_le_ncard v
  refine ⟨by omega,?_⟩
  intro a ha
  let S := {b ∈ Q | U a b}
  have bnd : (A \ {a}).ncard ≤ (Q \ S).ncard := by
    refine ncard_le_ncard_of_injOn f ?_ (inj.mono sdiff_subset)
    intro x hx
    exact ⟨hf x hx.1,fun z => hx.2 (u _ z.1 x hx.1 a ha (hg x hx.1) z.2)⟩
  have ss : S ⊆ Q := fun _ i => i.1
  have := ncard_le_ncard ss
  rw [ncard_sdiff_singleton_of_mem ha, ncard_sdiff ss] at bnd
  change S.ncard ≤ 1
  omega

theorem two_small {X Y : Set α} (x : X.ncard ≤ 1) (y : Y.ncard ≤ 1) (h : 3 ≤ Q.ncard) :
    ∃ b ∈ Q, b ∉ X ∧ b ∉ Y := by
  by_contra! z
  have u : Q ⊆ X ∪ Y := fun b hb => or_iff_not_imp_left.mpr (z b hb)
  have := ncard_le_ncard u
  have := ncard_union_le X Y
  omega

theorem cross (s : Sparse F 3) (d : Disjoint A B) (v : Q ⊆ B) (l : 3 ≤ A.ncard) (lq : 3 ≤ Q.ncard)
    (p : ∀ a ∈ A, ∃ b ∈ Q, ¬ Good F (move A a b))
    (u : ∀ a ∈ A, {b ∈ Q | ¬ Good F (move A a b)}.ncard ≤ 1)
    (z : ∀ b ∈ Q, {a ∈ A | ¬ Good F (move A a b)}.ncard ≤ 1)
    {a b : α} (ha : a ∈ A) (hb : b ∈ Q) (q : ¬ Good F (move B b a)) : False := by
  obtain ⟨i,hi,ne,n⟩ := two_small (X := {a}) (by simp) (z b hb) l
  obtain ⟨j,hj,m⟩ := p i hi
  have jb : j ≠ b := fun e => n ⟨hi,e ▸ m⟩
  obtain ⟨H,h,uh⟩ := bad.mp m
  obtain ⟨J,k,uk⟩ := bad.mp q
  have aj := disjoint_left.mp d ha
  have e : H = J := by
    apply s.shared h k (A := {a,j})
    · exact pair_subset (uh (Or.inr ⟨ha,Ne.symm (show i ≠ a from ne)⟩)) (uh (Or.inl rfl))
    · exact pair_subset (uk (Or.inl rfl)) (uk (Or.inr ⟨v hj,jb⟩))
    rw [ncard_pair (show a ≠ j from fun e => aj (e.symm ▸ v hj))]
  subst J
  obtain ⟨c,hc,cb,cj⟩ := two_small (X := {b}) (Y := {j}) (by simp) (by simp)
    lq
  have fail : ¬ Good F (move A i c) :=
    bad.mpr ⟨H,h,insert_subset_iff.mpr ⟨uk (Or.inr ⟨v hc,cb⟩),(insert_subset_iff.mp uh).2⟩⟩
  exact cj ((ncard_le_one_iff).mp (u i hi) ⟨hc,fail⟩ ⟨hj,m⟩)
