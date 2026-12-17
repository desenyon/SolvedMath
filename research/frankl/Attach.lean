import TwoBoxes

/-! Add a pivot to every nonempty projected row. Keep the empty
row and the whole red set as the only two rows avoiding the pivot. -/
open Finset
namespace Frankl.Palette
variable {d n : ℕ}
abbrev Ext (d n : ℕ) := Finset (Finset (Option (U d n)))

def tag (b : Bool) (S : Finset (U d n)) : Finset (Option (U d n)) :=
  if b then insert none (S.image some) else S.image some

@[simp] theorem some_tag {S : Finset (U d n)} {y : U d n} {b : Bool} :
    some y ∈ tag b S ↔ y ∈ S := by cases b <;> simp [tag]

@[simp] theorem none_tag {S : Finset (U d n)} {b : Bool} :
    none ∈ tag b S ↔ b = true := by cases b <;> simp [tag]

theorem tag_injective (b : Bool) : Function.Injective (tag (d := d) (n := n) b) := by
  intro S T h
  ext y
  rw [← some_tag (b := b),← some_tag (S := T) (b := b),h]

theorem tag_join (b c : Bool) (S T : Finset (U d n)) :
    tag b S ∪ tag c T = tag (b || c) (S ∪ T) := by
  ext (_|y) <;> simp

def extra (d n : ℕ) := (P d n).erase ∅
def F (d n : ℕ) : Ext d n := (B d n).image (tag false) ∪ (extra d n).image (tag true)

theorem not_tag (G : Family d n) {b c : Bool} (h : b ≠ c) (S : Finset (U d n)) :
    tag b S ∉ G.image (tag c) := by
  intro l
  obtain ⟨T,_,e⟩ := mem_image.mp l
  have a : none ∈ tag c T ↔ none ∈ tag b S := by rw [e]
  rw [none_tag,none_tag] at a
  cases b <;> cases c <;> simp_all

theorem separate (d n : ℕ) :
    Disjoint ((B d n).image (tag false)) ((extra d n).image (tag true)) := by
  apply disjoint_left.mpr
  intro S h q
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact not_tag _ (by decide) a q

theorem slices (S : Finset (U d n)) :
    (tag false S ∈ F d n ↔ S ∈ B d n) ∧ (tag true S ∈ F d n ↔ S ∈ extra d n) := by
  simp only [F,mem_union,not_tag (extra d n) (show false ≠ true by decide),
    not_tag (B d n) (show true ≠ false by decide),or_false,false_or]
  simp [mem_image,(tag_injective false).eq_iff,(tag_injective true).eq_iff]

theorem projected (S : Finset (U d n)) :
    S ∈ P d n ↔ tag false S ∈ F d n ∨ tag true S ∈ F d n := by
  rw [(slices _).1,(slices _).2,extra,mem_erase]
  by_cases e : S = ∅
  · simp [e,empty_p,B]
  exact ⟨fun h => .inr ⟨e,h⟩,fun h => h.elim (fun i => b_sub d n i) And.right⟩

theorem extra_join {S T : Finset (U d n)} (h : S ∈ extra d n) (j : T ∈ P d n) :
    S ∪ T ∈ extra d n := by
  obtain ⟨a,s⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨fun e => a (union_eq_empty.mp e).1,p_closed d n s j⟩

theorem closed (d n : ℕ) : Closed (F d n) := by
  intro S h R j
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp j with j|j <;>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp j <;>
    rw [tag_join]
  · exact (slices _).1.mpr (b_closed d n ha hb)
  · rw [union_comm]
    exact (slices _).2.mpr (extra_join hb (b_sub d n ha))
  · exact (slices _).2.mpr (extra_join ha (b_sub d n hb))
  exact (slices _).2.mpr (extra_join ha (mem_erase.mp hb).2)

theorem pivot_count (d n : ℕ) : (hit (F d n) none).card = (P d n).card - 1 := by
  have e : hit (F d n) none = (extra d n).image (tag true) := by
    ext S
    rw [mem_hit,F,mem_union]
    constructor
    · rintro ⟨h|h,k⟩
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h
        simp at k
      exact h
    intro h
    refine ⟨Or.inr h,?_⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    simp
  rw [e,card_image_of_injective _ (tag_injective _),extra,card_erase_of_mem (empty_p d n)]

theorem size (d n : ℕ) : (F d n).card = (P d n).card + 1 := by
  have h : 0 < (P d n).card := card_pos.mpr ⟨∅,empty_p d n⟩
  rw [F,card_union_of_disjoint (separate d n),card_image_of_injective _ (tag_injective _),
    card_image_of_injective _ (tag_injective _),extra,card_erase_of_mem (empty_p d n),
    B,card_insert_of_notMem (by simpa using (red_ne d n).symm),card_singleton]
  omega
end Frankl.Palette
