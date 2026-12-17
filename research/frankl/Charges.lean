import Repair
/-! In a one-element projection a strictly decreasing pair pays for its
own discrepancy. Both endpoints contain the deleted element upstairs. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {A B : Finset V} {x : V}

structure Rows (r : X → Finset V) (w : X → ℝ) : Prop where
  table : Table r
  mass : Mass r w

theorem Failure.rows (b : Failure r w) : Rows r w := ⟨b.table,b.mass⟩

theorem Rows.increasing (b : Rows r w) (ab : A ⊆ B) (hb : ∃ j, r j = B) :
    atRow r w A ≤ atRow r w B := by
  by_cases h : 0 < atRow r w A
  · obtain ⟨i,rfl⟩ := present h
    obtain ⟨j,rfl⟩ := hb
    rw [b.table.at_present,b.table.at_present]
    exact b.mass.inc ab
  exact (not_lt.mp h).trans (atRow_nonneg b.mass B)

abbrev kept (r : X → Finset V) (x : V) := (ground r).erase x
abbrev Views (r : X → Finset V) (x : V) := ↥(traces r (kept r x))
abbrev massAt (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) :=
  pushMass r w (kept r x) i.val
abbrev upperAt (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) :=
  atRow r w (insert x i.val)

theorem Rows.pair_of_drop (b : Rows r w)
    (a : A ∈ traces r (kept r x)) (hB : B ∈ traces r (kept r x))
    (s : A ⊆ B) (d : pushMass r w (kept r x) B < pushMass r w (kept r x) A) :
    BrokenPair r w x A B := by
  rw [two_weights _ a,two_weights _ hB] at d
  have z := atRow_nonneg b.mass B
  have l : atRow r w A ≤ atRow r w B + atRow r w (insert x B) := by
    obtain ⟨j,g⟩ := mem_traces.mp hB
    rw [view] at g
    by_cases q : x ∈ r j
    · have y : r j = insert x B := by rw [← g,insert_erase q]
      exact (b.increasing (s.trans (subset_insert _ _)) ⟨j,y⟩).trans
        (le_add_of_nonneg_left z)
    rw [erase_eq_of_notMem q] at g
    exact (b.increasing s ⟨j,g⟩).trans (le_add_of_nonneg_right (atRow_nonneg b.mass _))
  have twin : 0 < atRow r w (insert x A) := by linarith only [l,d]
  obtain ⟨i,eq⟩ := present twin
  have top := lift_top b.table hB s i eq
  have g := b.increasing (insert_subset_insert x s) top
  refine ⟨by linarith only [d,g,z],twin,top,?_,by linarith only [d,z]⟩
  intro hb
  exact d.not_ge (add_le_add (b.increasing s hb) g)

theorem Rows.charge (b : Rows r w) (i j : Views r x)
    (s : i.val ⊆ j.val) (d : massAt r w x j < massAt r w x i) :
    massAt r w x i - massAt r w x j ≤ atRow r w i.val ∧
    atRow r w i.val ≤ upperAt r w x i ∧ upperAt r w x i ≤ upperAt r w x j ∧
    ¬∃ l, r l = j.val := by
  have h := b.pair_of_drop i.property j.property s d
  have g := b.increasing (insert_subset_insert x s) h.top
  refine ⟨?_,b.increasing (subset_insert _ _) (present h.twin),g,h.hole⟩
  unfold massAt
  rw [two_weights _ i.property,two_weights _ j.property]
  linarith only [g,atRow_nonneg b.mass j.val]

/-- The same rule covers all comparable pairs. The hypothesis h permits
discarding the charge on rows known to be irrelevant to every drop. -/
theorem Rows.budget (b : Rows r w) (e : Views r x → ℝ)
    (p : ∀ i, 0 ≤ e i)
    (h : ∀ i j : Views r x, i.val ⊆ j.val → massAt r w x j < massAt r w x i →
      atRow r w i.val ≤ e i + e j) :
    Allowance (traceRow r (kept r x)) (massAt r w x) e := by
  refine ⟨p,?_⟩
  intro i j s
  rcases lt_or_ge (massAt r w x j) (massAt r w x i) with d|d
  · linarith only [(b.charge i j s d).1,h i j s d]
  linarith only [d,p i,p j]

theorem Rows.half_allowance (b : Rows r w) (x : V) :
    Allowance (traceRow r (kept r x)) (massAt r w x) (fun i => upperAt r w x i / 2) := by
  refine b.budget _ (fun _ => div_nonneg (atRow_nonneg b.mass _) (by norm_num)) ?_
  intro i j s d
  obtain ⟨_,a,g,_⟩ := b.charge i j s d
  linarith only [a,g]
end
end Frankl
