import Payments

/-! Supply a missing red point in the first block. When this would
not reach the all-red layer, fill the entire first block. -/
open Finset
namespace Frankl.Palette
noncomputable section
abbrev Node (d n : ℕ) := ↥(P d n)
abbrev pt (d n : ℕ) : U d n := (0,none)
abbrev ordinary (n : ℕ) {d : ℕ} (j : Fin d) : U d n := (0,some j)
variable {d n : ℕ}

def whole (d n : ℕ) : Finset (U d n) := univ.filter fun a => a.1 = 0

@[simp] theorem in_whole {i : Index n} {y : Slot d} :
    (i,y) ∈ whole d n ↔ i = 0 := by simp [whole]

theorem whole_in (d n : ℕ) : whole d n ∈ P d n := by
  apply mem_union_left
  rw [ordinary_iff]
  simp

def blueMap (j : Fin d) (a : Node d n) : Node d n :=
  ⟨insert (ordinary n j) a.val,by
    have g := p_closed d n (single_p (0:Index n) j) a.property
    rwa [singleton_union] at g⟩

def fill (a : Node d n) : Node d n :=
  if h : insert (pt d n) a.val ∈ box n (high d)
  then ⟨_,mem_union_right _ h⟩
  else ⟨_,p_closed d n a.property (whole_in d n)⟩

theorem enlarged (a : Node d n) : a.val ⊆ (fill a).val := by
  unfold fill
  split
  · exact subset_insert _ _
  exact subset_union_left

theorem filled (a : Node d n) : pt d n ∈ (fill a).val := by
  unfold fill
  split
  · exact mem_insert_self _ _
  exact mem_union_right _ (in_whole.mpr rfl)

theorem fill_outside (a : Node d n) {i : Index n} (h : i ≠ 0) (y : Slot d) :
    (i,y) ∈ (fill a).val ↔ (i,y) ∈ a.val := by
  unfold fill
  split <;> simp [h,pt]

theorem high_fill {a : Node d n} (hi : (fill a).val ∈ box n (high d)) :
    (fill a).val = insert (pt d n) a.val := by
  have g : insert (pt d n) a.val ∈ box n (high d) := by
    apply red_iff.mpr
    intro i
    by_cases h : i = 0
    · subst i;exact mem_insert_self _ _
    exact mem_insert_of_mem ((fill_outside a h none).mp (red_iff.mp hi i))
  simp [fill,g]

theorem high_others {a : Node d n} (m : pt d n ∉ a.val)
    (hi : (fill a).val ∈ box n (high d)) (i : Index n) (h : i ≠ 0) (y : Slot d) :
    (i,y) ∈ (fill a).val := by
  have l := (mem_union.mp a.property).resolve_right (fun u => m (red_iff.mp u 0))
  exact (fill_outside a h y).mpr (ordinary_iff.mp l i
    ((fill_outside a h none).mp (red_iff.mp hi i)) y)

def code (a : Node d n) := univ.filter fun j : Fin d => ordinary n j ∈ a.val

theorem fill_bound (b : Node d n) :
    (requests (rows (P d n)) (pt d n) fill b).card ≤ 2^d := by
  have h : (univ : Finset (Finset (Fin d))).card = 2^d := by simp
  rw [← h]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro a ha c hc eq
  obtain ⟨m,e⟩ := request_iff.mp ha
  obtain ⟨u,v⟩ := request_iff.mp hc
  apply Subtype.ext
  ext ⟨i,y⟩
  by_cases z : i = 0
  · subst i
    cases y with
    | none => exact iff_of_false m u
    | some j =>
      have hj : j ∈ code a ↔ j ∈ code c := by rw [eq]
      simpa [code,ordinary] using hj
  rw [← fill_outside a z,← fill_outside c z,e,v]

theorem high_bound {b : Node d n} (h : b.val ∈ box n (high d)) :
    (requests (rows (P d n)) (pt d n) fill b).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨m,e⟩ := request_iff.mp ha
  obtain ⟨u,v⟩ := request_iff.mp hc
  have z := congrArg Subtype.val (e.trans v.symm)
  rw [high_fill (e.symm ▸ h),high_fill (v.symm ▸ h)] at z
  apply Subtype.ext
  have t := congrArg (fun S => S.erase (pt d n)) z
  simpa only [erase_insert m,erase_insert u,rows] using t
end
end Frankl.Palette
