import AllRows

/-! The rows surviving deletion without a duplicate above them, as well
as the paired rows, participate in the avoiding test. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ} {x : V}

def Original (r : X → Finset V) (x : V) (i : Views r x) : Prop := ∃ a, r a = i.val

abbrev Lower (r : X → Finset V) (x : V) := {i : Views r x // Original r x i}

def lowerRow (r : X → Finset V) (x : V) (i : Lower r x) : Finset V := i.val.val

def lowerAt (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) : ℝ :=
  atRow r w i.val

theorem lower_iff {S : Finset V} :
    (∃ i, lowerRow r x i = S) ↔ (∃ a, r a = S) ∧ x ∉ S := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.property,missing i.val.property⟩
  rintro ⟨⟨a,rfl⟩,e⟩
  have d : r a ∈ traces r (kept r x) :=
    mem_traces.mpr ⟨a,by rw [view,erase_eq_of_notMem e]⟩
  exact ⟨⟨⟨r a,d⟩,a,rfl⟩,rfl⟩

theorem lower_ground (r : X → Finset V) (x : V) :
    ground (lowerRow r x) ⊆ kept r x := by
  intro y h
  obtain ⟨i,_,d⟩ := mem_biUnion.mp h
  exact view_sub i.val d

theorem Least.lower_live (b : Least r w) (hx : x ∈ ground r) :
    ∃ a y, y ∈ lowerRow r x a := by
  obtain ⟨i,k,h,d,_,_⟩ := b.twins hx
  have ne : (r i).Nonempty := by
    by_contra! e
    apply b.no_single hx
    exact ⟨k,by rw [d,e];rfl⟩
  obtain ⟨k,e⟩ := lower_iff.mpr (show (∃ a, r a = r i) ∧ x ∉ r i from ⟨⟨i,rfl⟩,h⟩)
  refine ⟨k,?_⟩
  rw [e]
  exact ne

theorem Least.lower_table (b : Least r w) (hx : x ∈ ground r) :
    Table (lowerRow r x) := by
  refine ⟨fun _ _ h => Subtype.ext (Subtype.ext h),?_,b.lower_live hx⟩
  intro i j
  apply lower_iff.mpr
  obtain ⟨a,ha⟩ := i.property
  obtain ⟨c,hc⟩ := j.property
  refine ⟨?_,?_⟩
  · obtain ⟨k,hk⟩ := b.table.join a c
    rw [ha,hc] at hk
    exact ⟨k,hk⟩
  simp only [lowerRow,mem_union,not_or]
  exact ⟨missing i.val.property,missing j.val.property⟩

theorem original_or_zero (m : Mass r w) (i : Views r x) :
    Original r x i ∨ lowerAt r w x i = 0 := by
  by_cases h : 0 < lowerAt r w x i
  · exact .inl (present h)
  exact .inr (le_antisymm (not_lt.mp h) (atRow_nonneg m _))

theorem upper_mono (b : Rows r w) {i j : Views r x}
    (s : i.val ⊆ j.val) :
    upperAt r w x i ≤ upperAt r w x j := by
  by_cases h : 0 < upperAt r w x i
  · obtain ⟨a,e⟩ := present h
    exact b.increasing (insert_subset_insert x s) (lift_top b.table j.property s a e)
  exact (not_lt.mp h).trans (atRow_nonneg b.mass _)

def testWeight (r : X → Finset V) (w : X → ℝ) (x : V) (i : Lower r x) : ℝ :=
  lowerAt r w x i.val + 2 * upperAt r w x i.val

theorem Rows.test_mass (b : Rows r w) (x : V) :
    Mass (lowerRow r x) (testWeight r w x) := by
  refine ⟨fun _ => add_nonneg (atRow_nonneg b.mass _)
    (mul_nonneg (by norm_num) (atRow_nonneg b.mass _)),?_⟩
  intro i j h
  exact add_le_add (b.increasing h j.property)
    (mul_le_mul_of_nonneg_left (upper_mono b (i := i.val) (j := j.val) h) (by norm_num))

theorem Least.lower_wins (b : Least r w) (hx : x ∈ ground r) :
    ∃ y ∈ kept r x, 0 ≤ score (lowerRow r x) (testWeight r w x) y := by
  have t := b.lower_table hx
  have s := lower_ground r x
  obtain ⟨p,c⟩ := b.smaller t ((card_le_card s).trans_lt (card_lt_card (erase_ssubset hx)))
  obtain ⟨y,h,e⟩ := c.toLaw.pick _ (c.safe _ (b.rows.test_mass x)) t
  exact ⟨y,s h,e⟩
end
end Frankl
