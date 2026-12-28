module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Circuit

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical
variable {E V K : Type} [Fintype E] [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] (F : Type) [Field F] [Module F V] [Module.Finite F V] (v : E → V)

def dim (S : Set E) : ℕ := finrank F (span F (v '' S))

omit [Fintype E] in
theorem submod (S T : Set E) :
    dim F v (S ∪ T) + dim F v (S ∩ T) ≤ dim F v S + dim F v T := by
  unfold dim
  rw [image_union,span_union,←finrank_sup_add_finrank_inf_eq (span F (v '' S)) (span F (v '' T))]
  apply Nat.add_le_add_left
  exact Submodule.finrank_mono (le_inf (span_mono (image_mono inter_subset_left))
    (span_mono (image_mono inter_subset_right)))

omit [Fintype E] in
theorem dim_zero : dim F v ∅ = 0 := by simp [dim]

omit [Module.Finite F V] in
theorem dim_iff (S : Set E) : LinearIndepOn F v S ↔ S.ncard ≤ dim F v S := by
  rw [LinearIndepOn,linearIndependent_iff_card_le_finrank_span]
  have e : range (fun i : S => v i.val) = v '' S := by ext; simp
  rw [e,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rfl

def valid (X Y : Set E) : Prop :=
  ∀ S : Set E, S.ncard ≤ dim F v (S ∩ X) + dim F v (S ∩ Y)

theorem trim {X Y : Set E} (h : valid F v X Y) (x : E) :
    valid F v (X \ {x}) Y ∨ valid F v X (Y \ {x}) := by
  by_contra! bad
  unfold valid at bad
  push Not at bad
  obtain ⟨⟨S,s⟩,⟨T,t⟩⟩ := bad
  have a : x ∈ S := by
    by_contra u
    rw [show S ∩ (X \ {x}) = S ∩ X by grind] at s
    exact (h S).not_gt s
  have b : x ∈ T := by
    by_contra u
    rw [show T ∩ (Y \ {x}) = T ∩ Y by grind] at t
    exact (h T).not_gt t
  have l := submod F v (S ∩ (X \ {x})) (T ∩ X)
  have r := submod F v (S ∩ Y) (T ∩ (Y \ {x}))
  rw [show S ∩ (X \ {x}) ∪ T ∩ X = (S ∪ T) ∩ X by grind,
    show S ∩ (X \ {x}) ∩ (T ∩ X) = ((S ∩ T) \ {x}) ∩ X by grind] at l
  rw [show S ∩ Y ∪ T ∩ (Y \ {x}) = (S ∪ T) ∩ Y by grind,
    show S ∩ Y ∩ (T ∩ (Y \ {x})) = ((S ∩ T) \ {x}) ∩ Y by grind] at r
  have u := h (S ∪ T)
  have w := h ((S ∩ T) \ {x})
  have p := ncard_sdiff_singleton_add_one (show x ∈ S ∩ T from ⟨a,b⟩)
  have q := ncard_union_add_ncard_inter S T
  omega

theorem color (h : ∀ S, S.ncard ≤ 2 * dim F v S) :
    ∃ X Y : Set E, LinearIndepOn F v X ∧ LinearIndepOn F v Y ∧ X ∪ Y = univ := by
  have ex : ∃ m : ℕ, ∃ X Y, valid F v X Y ∧ (X ∩ Y).ncard = m := by
    refine ⟨_,univ,univ,?_,rfl⟩
    intro S
    simpa [two_mul] using h S
  obtain ⟨X,Y,g,e⟩ := Nat.find_spec ex
  have a : X ∩ Y = ∅ := by
    by_contra b
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr b
    have p := ncard_sdiff_singleton_add_one hx
    have l : Nat.find ex ≤ ((X ∩ Y) \ {x}).ncard := by
      apply Nat.find_min' ex
      rcases trim F v g x with t|t
      · exact ⟨_,_,t,by rw [show (X \ {x}) ∩ Y = (X ∩ Y) \ {x} by grind]⟩
      exact ⟨_,_,t,by rw [show X ∩ (Y \ {x}) = (X ∩ Y) \ {x} by grind]⟩
    omega
  refine ⟨X,Y,(dim_iff F v X).mpr ?_,(dim_iff F v Y).mpr ?_,?_⟩
  · simpa [a,dim_zero] using g X
  · simpa [inter_comm Y X,a,dim_zero] using g Y
  apply eq_univ_of_forall
  intro x
  by_contra t
  have z := g {x}
  rw [show {x} ∩ X = ∅ by grind,show {x} ∩ Y = ∅ by grind,dim_zero,ncard_singleton] at z
  omega
