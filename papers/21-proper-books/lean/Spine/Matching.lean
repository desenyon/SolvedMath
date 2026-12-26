module
public import Spine.Price
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
namespace Spine
open Finset
variable {C : Type} [DecidableEq C] [Inhabited C] {k : ℕ}

abbrev View (C : Type) (k : ℕ) := (_i : Fin k) × (Fin k → C)
def views (x : Fin k → C) : Finset (View C k) :=
  univ.image fun i => ⟨i,hide i x⟩

theorem views_union (S : Family C k) (A : Finset S) :
    A.biUnion (fun x => views x.val) = univ.sigma (proj (A.image Subtype.val)) := by
  ext p
  rcases p with ⟨i,y⟩
  simp only [mem_biUnion,views,mem_image,mem_univ,true_and,mem_sigma,proj]
  constructor
  · rintro ⟨x,hx,j,h⟩
    cases h
    exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨x,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,i,rfl⟩

theorem match_spine (S : Family C k) (h : ∀ T ⊆ S, ¬ deficient T) :
    ∃ g : View C k → C, ∀ x ∈ S, ∃ i, g ⟨i,hide i x⟩ = x i := by
  have hh : ∀ A : Finset S, #A ≤ #(A.biUnion (fun x => views x.val)) := by
    intro A
    rw [views_union,card_sigma]
    have ht : A.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      exact b.property
    have g := le_of_not_gt (h _ ht)
    rwa [card_image_of_injective A Subtype.val_injective] at g
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : S => views x.val)).mp hh
  let value := fun x : S => x.val (f x).1
  refine ⟨Function.extend f value (fun _ => default),?_⟩
  intro x hx
  let z : S := ⟨x,hx⟩
  obtain ⟨i,_,he⟩ := mem_image.mp (ha z)
  refine ⟨i,?_⟩
  change Function.extend f value _ ⟨i,hide i z.val⟩ = z.val i
  rw [he,hf.extend_apply]
  unfold value
  rw [← he]

theorem covered_mass (S : Family C k) (g : View C k → C)
    (h : ∀ x ∈ S, ∃ i, g ⟨i,hide i x⟩ = x i) :
    #S ≤ mass univ S := by
  choose f hf using fun x : S => h _ x.property
  let m : S → View C k := fun x => ⟨f x,hide (f x) x.val⟩
  have hi : Function.Injective m := by
    intro x y he
    have e : f x = f y := congrArg Sigma.fst he
    have hu : hide (f x) x.val = hide (f y) y.val :=
      congrArg (fun p : View C k => p.2) he
    have hv : x.val (f x) = y.val (f y) := by
      rw [← hf x,← hf y]
      exact congrArg g he
    rw [← e] at hu hv
    apply Subtype.ext
    funext j
    by_cases hj : j = f x
    · rw [hj]; exact hv
    exact hide_iff.mp hu j hj
  have hsub : S.attach.image m ⊆ univ.sigma (proj S) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨mem_univ _,mem_image_of_mem _ x.property⟩
  have hg := card_le_card hsub
  rwa [card_image_of_injective _ hi,card_attach,card_sigma] at hg
