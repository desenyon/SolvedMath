import Payout

/-! A monotone section of the projection misses just one row. -/
open Finset
namespace Frankl.Palette
noncomputable section
abbrev Target (d n : ℕ) := ↥(F d n)
variable {d n : ℕ}

def lift (a : Node d n) : Target d n :=
  if h : a.val = ∅ then ⟨tag false a.val,(slices _).1.mpr (by simp [h,B])⟩
  else ⟨tag true a.val,(slices _).2.mpr (mem_erase.mpr ⟨h,a.property⟩)⟩

def base (d n : ℕ) : Target d n :=
  ⟨tag false (red d n),(slices _).1.mpr (by simp [B])⟩

@[simp] theorem some_lift (a : Node d n) (y : U d n) :
    some y ∈ (lift a).val ↔ y ∈ a.val := by unfold lift;split <;> simp

@[simp] theorem none_lift (a : Node d n) :
    none ∈ (lift a).val ↔ a.val ≠ ∅ := by unfold lift;split <;> simp_all

theorem lift_inj (d n : ℕ) : Function.Injective (lift (d := d) (n := n)) := by
  intro a b e
  apply Subtype.ext
  ext y
  rw [← some_lift,← some_lift b,e]

theorem missing (d n : ℕ) : base d n ∉ univ.image lift := by
  intro h
  obtain ⟨a,_,e⟩ := mem_image.mp h
  have t : none ∉ (lift a).val := by rw [e];simp [base]
  have z : a.val = ∅ := by simpa using t
  have g : some (pt d n) ∈ (lift a).val := by rw [e];simp [base,pt]
  simp [z] at g

theorem split_rows (d n : ℕ) : (univ : Finset (Target d n)) =
    insert (base d n) (univ.image lift) := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_insert_of_notMem (missing d n),card_image_of_injective _ (lift_inj d n)]
  simp [Target,Node,size]

theorem pull {w : Target d n → ℝ} (m : Mass (rows (F d n)) w) :
    Mass (rows (P d n)) (w ∘ lift) := by
  refine ⟨fun i => m.pos _,?_⟩
  intro a b h
  apply m.inc
  change (lift a).val ⊆ (lift b).val
  change a.val ⊆ b.val at h
  rintro (_|y) q
  · rw [none_lift] at q ⊢
    exact fun e => q (subset_empty.mp (e ▸ h))
  exact (some_lift b y).mpr (h ((some_lift a y).mp q))

theorem base_below (d n : ℕ) : (base d n).val ⊆ (lift (hub d n)).val := by
  rintro (_|y) h
  · simp [base] at h
  simpa only [base,some_tag,some_lift,hub] using h

theorem score_lift (w : Target d n → ℝ) (y : U d n) :
    score (rows (F d n)) w (some y) = w (base d n) * (sign y (red d n):ℝ) +
      score (rows (P d n)) (w ∘ lift) y := by
  rw [score,split_rows,sum_insert (missing d n),sum_image (lift_inj d n).injOn,score]
  simp only [rows,base,sign,some_tag,some_lift,Function.comp_apply]
end
end Frankl.Palette
