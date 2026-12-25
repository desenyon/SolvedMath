module

public import Weight.Colors

@[expose] public section
noncomputable section
namespace Weight.Colors
open Finset
open scoped Classical
variable {d K B : ℕ}

abbrev Pick (d B : ℕ) := ↥(univ.powersetCard d : Finset (Finset (Fin B)))
abbrev Index (d K B : ℕ) := Pick d B × Code d K
abbrev Name (d K B : ℕ) := ((Fin B) × (Fin K → Bool)) ⊕ (Index d K B × Fin d)

def pos (s : Pick d B) : Fin d ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact (mem_powersetCard.mp s.property).2)).symm

def main (u : Index d K B) (a : Bool) (i : Fin d) : Name d K B :=
  .inl ((pos u.1 i).val, ink u.2 a i)

def stub (u : Index d K B) (i : Fin d) : Name d K B := .inr (u,i)

def M (u : Index d K B) (a : Bool) := univ.image (main u a)
def W (u : Index d K B) := univ.image (stub u)

def rank (u : Index d K B) := K - (col u.2).val

theorem main_inj (u : Index d K B) (a : Bool) : Function.Injective (main u a) := by
  intro i j h
  exact (pos u.1).injective (Subtype.ext (congrArg Prod.fst (Sum.inl.inj h)))

theorem stub_inj (u : Index d K B) : Function.Injective (stub u) := by
  intro i j h
  exact (Prod.mk.inj (Sum.inr.inj h)).2

theorem card_M (u : Index d K B) (a : Bool) : (M u a).card = d := by
  rw [M,card_image_of_injective _ (main_inj ..),card_univ,Fintype.card_fin]

theorem card_W (u : Index d K B) : (W u).card = d := by
  rw [W,card_image_of_injective _ (stub_inj _),card_univ,Fintype.card_fin]

theorem mw (u v : Index d K B) (a : Bool) : Disjoint (M u a) (W v) := by
  rw [disjoint_left]
  intro x hx hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hw
  contradiction

theorem ww {u v : Index d K B} (hne : u ≠ v) : Disjoint (W u) (W v) := by
  rw [disjoint_left]
  intro x hx hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hw
  exact hne (Prod.mk.inj (Sum.inr.inj he)).1.symm

theorem mm (u : Index d K B) {a b : Bool} (hne : a ≠ b) : Disjoint (M u a) (M u b) := by
  rw [disjoint_left]
  intro x hx hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hw
  have hl := congrFun (Prod.mk.inj (Sum.inl.inj he)).2 (col u.2)
  exact hne (by simpa using hl.symm)

theorem mixed {u v : Index d K B} {a b c : Bool} (hs : M v c ⊆ M u a ∪ M u b) :
    u.1 = v.1 ∧ ∀ i, ∃ f : Bool, ink u.2 f i = ink v.2 c i := by
  have hx (i : Fin d) : ∃ j : Fin d, ∃ f, (pos v.1 i).val = (pos u.1 j).val ∧
      ink u.2 f j = ink v.2 c i := by
    have hi := hs (show main v c i ∈ M v c from mem_image_of_mem _ (mem_univ i))
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      obtain ⟨hm,hl⟩ := Prod.mk.inj (Sum.inl.inj he)
      exact ⟨j,a,hm.symm,hl⟩
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      obtain ⟨hm,hl⟩ := Prod.mk.inj (Sum.inl.inj he)
      exact ⟨j,b,hm.symm,hl⟩
  have he : u.1 = v.1 := by
    have hsub : v.1.val ⊆ u.1.val := by
      intro x h
      obtain ⟨i,hi⟩ := (pos v.1).surjective ⟨x,h⟩
      obtain ⟨j,f,hj,_⟩ := hx i
      rw [hi] at hj
      exact (show x = (pos u.1 j).val from hj).symm ▸ (pos u.1 j).property
    apply Subtype.ext
    exact (eq_of_subset_of_card_le hsub (by rw [(mem_powersetCard.mp u.1.property).2,
      (mem_powersetCard.mp v.1.property).2])).symm
  refine ⟨he,fun i => ?_⟩
  obtain ⟨j,f,hj,hf⟩ := hx i
  rw [he] at hj
  obtain rfl := (pos v.1).injective (Subtype.ext hj)
  exact ⟨f,hf⟩

theorem same {u v : Index d K B} {a b : Bool} (he : M u a = M v b) : u = v := by
  have h1 := (mixed (u:=u) (v:=v) (a:=a) (b:=a) (c:=b) (by rw [he,union_idempotent])).1
  refine Prod.ext h1 (recover (a:=a) (b:=b) ?_)
  intro i
  have hi : main v b i ∈ M u a := he.symm ▸ (show main v b i ∈ M v b from
    mem_image_of_mem _ (mem_univ i))
  obtain ⟨j,_,heq⟩ := mem_image.mp hi
  obtain ⟨hm,hl⟩ := Prod.mk.inj (Sum.inl.inj heq)
  change (pos u.1 j).val = (pos v.1 i).val at hm
  rw [h1] at hm
  obtain rfl := (pos v.1).injective (Subtype.ext hm)
  exact hl

theorem no_mixing {u v : Index d K B} {a b c : Bool}
    (hr : rank u ≤ rank v) (hne : a ≠ b) (hs : M v c ⊆ M u a ∪ M u b) :
    M v c = M u a ∨ M v c = M u b := by
  obtain ⟨h1,h2⟩ := mixed hs
  have he : col v.2 = col u.2 := by
    apply first (b:=c)
    · unfold rank at hr; omega
    · intro i
      obtain ⟨f,hf⟩ := h2 i
      exact ⟨f,by rw [hf,ink_col]⟩
  have heq : u = v := by
    refine Prod.ext h1 (recover (a:=c) (b:=c) ?_)
    intro i
    obtain ⟨f,hf⟩ := h2 i
    have hfc := congrFun hf (col u.2)
    rw [ink_col, ← he, ink_col] at hfc
    exact hfc ▸ hf
  subst v
  cases a <;> cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (hne rfl).elim

end Weight.Colors
