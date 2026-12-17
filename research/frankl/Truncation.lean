import Remainder

/-! A uniform cut of an increasing projected weight is realized by
two increasing weights, one on each table. -/
open Finset
namespace Frankl.Twins
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x y : V} {g : Views r x → ℝ} {e : ℝ}

def proj (r : X → Finset V) (x : V) (a : X) : Views r x :=
  ⟨_,mem_traces.mpr ⟨a,rfl⟩⟩

def clip (g : Views r x → ℝ) (e : ℝ) (a : X) := min (g (proj r x a)) e
def tail (g : Views r x → ℝ) (e : ℝ) (i : Views r x) := max (g i - e) 0
def extra (g : Views r x → ℝ) (e : ℝ) (i : Views r x) :=
  if Twin r x i then min (g i) e else 0

theorem clip_mass (m : Mass (P r x) g) (he : 0 ≤ e) : Mass r (clip g e) := by
  refine ⟨fun a => le_min (m.pos _) he,?_⟩
  intro a b h
  exact min_le_min (m.inc (show P r x (proj r x a) ⊆ P r x (proj r x b) from
    inter_subset_inter h (Subset.refl _))) le_rfl

theorem tail_mass (m : Mass (P r x) g) (e : ℝ) : Mass (P r x) (tail g e) :=
  ⟨fun _ => le_max_right _ _,fun _ _ h => max_le_max (sub_le_sub (m.inc h) le_rfl) le_rfl⟩

theorem lower_clip (t : Table r) (g : Views r x → ℝ) (e : ℝ) {i : Views r x}
    (h : Original r x i) : lowerAt r (clip g e) x i = min (g i) e := by
  obtain ⟨a,k⟩ := h
  have z : proj r x a = i := Subtype.ext (by
    change r a ∩ kept r x = i.val
    rw [view,k,erase_eq_of_notMem (missing i.property)])
  rw [lowerAt,← k,t.at_present,clip,z]

theorem upper_clip (t : Table r) (g : Views r x → ℝ) (e : ℝ) {i : Views r x}
    (h : ∃ a, r a = insert x i.val) : upperAt r (clip g e) x i = min (g i) e := by
  obtain ⟨a,k⟩ := h
  have z : proj r x a = i := Subtype.ext (by
    change r a ∩ kept r x = i.val
    rw [view,k,erase_insert (missing i.property)])
  rw [upperAt,← k,t.at_present,clip,z]

theorem clipped_extra (t : Table r) (m : Mass (P r x) g) (he : 0 ≤ e) :
    cheap r (clip g e) x = extra g e := by
  funext i
  unfold extra
  split
  · next h => rw [cheap,lower_clip t g e h.1,upper_clip t g e h.2,min_self]
  · next h => exact cheap_zero (clip_mass m he) h

theorem clipped_heavy (t : Table r) (m : Mass (P r x) g) (he : 0 ≤ e) :
    heavy r (clip g e) x + tail g e = g := by
  funext i
  have b : Rows r (clip g e) := ⟨t,clip_mass m he⟩
  have a : heavy r (clip g e) x i = min (g i) e := by
    unfold heavy
    by_cases h : ∃ j, r j = insert x i.val
    · exact (max_eq_right (b.increasing (subset_insert _ _) h)).trans (upper_clip t g e h)
    have u := (either_copy i).resolve_right h
    have z : upperAt r (clip g e) x i ≤ 0 := le_of_not_gt fun q => h (present q)
    exact (max_eq_left (z.trans (atRow_nonneg b.mass _))).trans (lower_clip t g e u)
  rw [Pi.add_apply,a,tail]
  rcases le_total (g i) e with k|k
  · rw [min_eq_left k,max_eq_right (sub_nonpos.mpr k),add_zero]
  rw [min_eq_right k,max_eq_left (sub_nonneg.mpr k)]
  linarith only []

theorem clipped (t : Table r) (m : Mass (P r x) g) (he : 0 ≤ e) (hy : y ∈ kept r x) :
    score r (clip g e) y + score (P r x) (tail g e) y =
      score (P r x) g y + score (P r x) (extra g e) y := by
  rw [split_score _ _ hy,clipped_extra t m he,add_right_comm,← score_add,clipped_heavy t m he]
end
end Frankl.Twins
