import Clash

/-! Attach a new element named none. Deleting it and forgetting repeated
rows leaves P. The rows occurring with both choices form T. -/
open Finset
namespace Frankl.Obstacle
abbrev Extended := Finset (Finset (Option U))

def tag (b : Bool) (S : Finset U) : Finset (Option U) :=
  if b then insert none (S.image some) else S.image some

@[simp] theorem some_tag {S : Finset U} {y : U} {b : Bool} :
    some y ∈ tag b S ↔ y ∈ S := by cases b <;> simp [tag]

@[simp] theorem none_tag {S : Finset U} {b : Bool} :
    none ∈ tag b S ↔ b = true := by cases b <;> simp [tag]

theorem tag_injective (b : Bool) : Function.Injective (tag b) := by
  intro S T h
  ext y
  rw [← some_tag (b := b),← some_tag (S := T) (b := b),h]

theorem tag_join (b c : Bool) (S T : Finset U) :
    tag b S ∪ tag c T = tag (b || c) (S ∪ T) := by
  ext (_|y) <;> simp

def extra := P.erase ∅
def F : Extended := B.image (tag false) ∪ extra.image (tag true)

theorem not_tag (G : Family) {b c : Bool} (n : b ≠ c) (S : Finset U) :
    tag b S ∉ G.image (tag c) := by
  intro h
  obtain ⟨T,_,e⟩ := mem_image.mp h
  have h' : none ∈ tag c T ↔ none ∈ tag b S := by rw [e]
  rw [none_tag,none_tag] at h'
  cases b <;> cases c <;> simp_all

theorem slices (S : Finset U) :
    (tag false S ∈ F ↔ S ∈ B) ∧ (tag true S ∈ F ↔ S ∈ extra) := by
  simp only [F,mem_union,not_tag extra (show false ≠ true by decide),
    not_tag B (show true ≠ false by decide),or_false,false_or]
  simp [mem_image,(tag_injective false).eq_iff,(tag_injective true).eq_iff]

theorem extra_join {S T : Finset U} (h : S ∈ extra) (j : T ∈ P) :
    S ∪ T ∈ extra := by
  obtain ⟨d,s⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨fun e => d (union_eq_empty.mp e).1,p_closed s j⟩

theorem F_closed : Closed F := by
  intro S h R j
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp j with j|j <;>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp j <;>
    rw [tag_join]
  · exact (slices _).1.mpr (b_closed ha hb)
  · rw [union_comm]
    exact (slices _).2.mpr (extra_join hb (sub ha))
  · exact (slices _).2.mpr (extra_join ha (sub hb))
  exact (slices _).2.mpr (extra_join ha (mem_erase.mp hb).2)

structure Deletion (H : Extended) (proj avoid both : Family) : Prop where
  closed : Closed H
  live : Active H
  pivot : 0 < (hit H none).card
  full : univ ∈ proj
  projected : ∀ S, S ∈ proj ↔ tag false S ∈ H ∨ tag true S ∈ H
  absent : ∀ S, S ∈ avoid ↔ tag false S ∈ H
  paired : ∀ S, S ∈ both ↔ tag false S ∈ H ∧ tag true S ∈ H

theorem sizes : F.card = 6436407 ∧ (hit F none).card = 6436374 := by
  have a : Disjoint (B.image (tag false)) (extra.image (tag true)) := by
    apply disjoint_left.mpr
    intro S h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact not_tag _ (by decide) _
  have s : extra.card = 6436374 := by
    rw [extra,card_erase_of_mem (sub empty_B),counts.1]
  have u : hit F none = extra.image (tag true) := by
    ext S
    constructor
    · intro h
      obtain ⟨d,e⟩ := mem_hit.mp h
      rcases mem_union.mp d with l|l
      · obtain ⟨T,_,rfl⟩ := mem_image.mp l
        simp at e
      exact l
    intro h
    obtain ⟨T,g,rfl⟩ := mem_image.mp h
    exact mem_hit.mpr ⟨(slices T).2.mpr g,none_tag.mpr rfl⟩
  rw [F,card_union_of_disjoint a,card_image_of_injective _ (tag_injective false),
    card_image_of_injective _ (tag_injective true),counts.2.1,s]
  change 33 + 6436374 = 6436407 ∧ (hit F none).card = 6436374
  rw [u,card_image_of_injective _ (tag_injective true),s]
  decide

theorem deletion : Deletion F P B T := by
  have m : 0 < (hit F none).card := by rw [sizes.2];decide
  obtain ⟨s,h⟩ := card_pos.mp m
  refine ⟨F_closed,⟨s,(mem_hit.mp h).1,none,(mem_hit.mp h).2⟩,m,mem_union_right _ blue_top,
    fun S => ?_,fun S => (slices S).1.symm,fun S => ?_⟩
  · rw [(slices S).1,(slices S).2,extra,mem_erase]
    by_cases e : S = ∅
    · simp [e,empty_B,sub empty_B]
    exact ⟨fun h => .inr ⟨e,h⟩,fun h => h.elim (fun i => sub i) And.right⟩
  rw [(slices S).1,(slices S).2,T,mem_erase,extra,mem_erase]
  exact ⟨fun h => ⟨h.2,h.1,sub h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩

theorem obstruction : ∃ (H : Extended) (proj avoid both : Family),
    Deletion H proj avoid both ∧ Abundant H ∧ ¬Shares proj both ∧ ¬Shares proj avoid :=
  ⟨F,P,B,T,deletion,⟨none,deletion.pivot,by rw [sizes.1,sizes.2];decide⟩,clash⟩
end Frankl.Obstacle
