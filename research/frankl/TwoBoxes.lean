import ProductRows

/-! The projection is the union of two products meeting exactly
at the full row. Each ordinary singleton occurs in this projection. -/
open Finset
namespace Frankl.Palette
variable {d n : ℕ}

def red (d n : ℕ) : Finset (U d n) := univ.filter fun a => a.2 = none

@[simp] theorem mem_red {i : Index n} {y : Slot d} : (i,y) ∈ red d n ↔ y = none := by
  simp [red]

theorem red_ne (d n : ℕ) : red d n ≠ ∅ :=
  (show (red d n).Nonempty from ⟨(0,none),by simp⟩).ne_empty

def P (d n : ℕ) : Family d n := box n (low d) ∪ box n (high d)
def B (d n : ℕ) : Family d n := {∅,red d n}

theorem ordinary_iff {S : Finset (U d n)} :
    S ∈ box n (low d) ↔ ∀ i, (i,none) ∈ S → ∀ y, (i,y) ∈ S := by
  rw [box_iff]
  constructor
  · intro h i m y
    have e := (low_iff.mp (h i)).resolve_right (not_not.mpr (in_block.mpr m))
    exact in_block.mp (show y ∈ atBlock S i by rw [e];exact mem_univ _)
  intro h i
  apply low_iff.mpr
  by_cases t : (i,none) ∈ S
  · exact Or.inl (eq_univ_of_forall fun y => in_block.mpr (h i t y))
  exact Or.inr (mt in_block.mp t)

theorem red_iff {S : Finset (U d n)} : S ∈ box n (high d) ↔ ∀ i, (i,none) ∈ S := by
  simp only [box_iff,high_iff,in_block]

theorem full_low : (univ : Finset (U d n)) ∈ box n (low d) :=
  ordinary_iff.mpr fun _ _ _ => mem_univ _

theorem full_high : (univ : Finset (U d n)) ∈ box n (high d) :=
  red_iff.mpr fun _ => mem_univ _

theorem intersect (d n : ℕ) : box n (low d) ∩ box n (high d) = {univ} := by
  ext S
  rw [mem_inter,mem_singleton]
  exact ⟨fun h => eq_univ_of_forall fun ⟨i,y⟩ =>
    ordinary_iff.mp h.1 i (red_iff.mp h.2 i) y,by rintro rfl; exact ⟨full_low,full_high⟩⟩

theorem p_closed (d n : ℕ) : Closed (P d n) := by
  intro A ha D hd
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp hd with hd|hd
    · apply mem_union_left
      apply ordinary_iff.mpr
      intro i h y
      exact (mem_union.mp h).elim
        (fun e => mem_union_left _ (ordinary_iff.mp ha i e y))
        (fun e => mem_union_right _ (ordinary_iff.mp hd i e y))
    exact mem_union_right _ (red_iff.mpr fun i => mem_union_right _ (red_iff.mp hd i))
  exact mem_union_right _ (red_iff.mpr fun i => mem_union_left _ (red_iff.mp ha i))

theorem b_closed (d n : ℕ) : Closed (B d n) := by
  intro A h D k
  simp [B] at h k
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [B]

theorem b_sub (d n : ℕ) : B d n ⊆ P d n := by
  intro A h
  simp [B] at h
  rcases h with rfl|rfl
  · exact mem_union_left _ (ordinary_iff.mpr fun _ h => False.elim (notMem_empty _ h))
  exact mem_union_right _ (red_iff.mpr fun _ => by simp)

theorem empty_p (d n : ℕ) : ∅ ∈ P d n := b_sub d n (by simp [B])

theorem single_p (i : Index n) (j : Fin d) : {(i,some j)} ∈ P d n := by
  apply mem_union_left
  exact ordinary_iff.mpr fun k h => False.elim (by simp at h)

theorem p_count (d n : ℕ) :
    (P d n).card + 1 = (2^d+1)^(n+2) + (2^d)^(n+2) := by
  have e := card_union_add_card_inter (box n (low d)) (box n (high d))
  rwa [intersect,card_singleton,box_card,box_card,low_card,high_card] at e
end Frankl.Palette
