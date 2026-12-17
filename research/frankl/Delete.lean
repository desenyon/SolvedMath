import Projection

/-! With one deleted element the two fibers have a precise shape. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {A B : Finset V} {x : V} {p : V → ℝ}

def atRow (r : X → Finset V) (w : X → ℝ) (A : Finset V) : ℝ :=
  ∑ i, if r i = A then w i else 0

theorem atRow_nonneg (m : Mass r w) (A : Finset V) : 0 ≤ atRow r w A := by
  apply sum_nonneg
  intro i _
  split
  · exact m.pos _
  exact le_rfl

theorem Table.at_present (t : Table r) (w : X → ℝ) (i : X) : atRow r w (r i) = w i := by
  unfold atRow
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ h
  simp [t.inj.ne h]

theorem present (pos : 0 < atRow r w A) : ∃ i, r i = A := by
  by_contra! hn
  simp [atRow,hn] at pos

theorem Failure.increasing (b : Failure r w) (ab : A ⊆ B) (hb : ∃ j, r j = B) :
    atRow r w A ≤ atRow r w B := by
  by_cases h : 0 < atRow r w A
  · obtain ⟨i,rfl⟩ := present h
    obtain ⟨j,rfl⟩ := hb
    rw [b.table.at_present,b.table.at_present]
    exact b.mass.inc ab
  exact (not_lt.mp h).trans (atRow_nonneg b.mass B)

theorem view (r : X → Finset V) (x : V) (i : X) :
    r i ∩ (ground r).erase x = (r i).erase x := by
  rw [inter_erase,inter_eq_left.mpr (row_sub _ _)]

theorem missing (h : A ∈ traces r ((ground r).erase x)) : x ∉ A := by
  obtain ⟨i,rfl⟩ := mem_traces.mp h
  rw [view]
  exact notMem_erase _ _

theorem two_weights (w : X → ℝ) (h : A ∈ traces r ((ground r).erase x)) :
    pushMass r w ((ground r).erase x) A = atRow r w A + atRow r w (insert x A) := by
  have d := missing h
  rw [pushMass,fiber,sum_filter,atRow,atRow,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [view]
  by_cases e : x ∈ r i
  · have ne : r i ≠ A := by rintro rfl; exact d e
    have iff : (r i).erase x = A ↔ r i = insert x A :=
      ⟨fun t => by rw [← t,insert_erase e],fun t => by rw [t,erase_insert d]⟩
    simp [ne,iff]
  have ne : r i ≠ insert x A := fun s => e (by rw [s];exact mem_insert_self _ _)
  simp [erase_eq_of_notMem e,ne]

theorem lift_top (t : Table r) (hb : B ∈ traces r ((ground r).erase x))
    (s : A ⊆ B) (i : X) (e : r i = insert x A) : ∃ l, r l = insert x B := by
  obtain ⟨j,h⟩ := mem_traces.mp hb
  rw [view] at h
  obtain ⟨l,g⟩ := t.join i j
  refine ⟨l,?_⟩
  rw [g,e,← h]
  rw [← h] at s
  have d := s.trans (erase_subset _ _)
  ext y
  simp only [mem_union,mem_insert,mem_erase]
  by_cases ey : y = x
  · simp [ey]
  simp [ey,or_iff_right_of_imp (show y ∈ A → y ∈ r j from fun a => d a)]

structure BrokenPair (r : X → Finset V) (w : X → ℝ) (x : V) (A B : Finset V) : Prop where
  base : 0 < atRow r w A
  twin : 0 < atRow r w (insert x A)
  top : ∃ l, r l = insert x B
  hole : ¬∃ j, r j = B
  limit : atRow r w (insert x B) < atRow r w A + atRow r w (insert x A)

theorem Reversal.pair (e : Reversal r w ((ground r).erase x) p A B)
    (b : Failure r w) : BrokenPair r w x A B := by
  have h := e.drop
  rw [two_weights _ e.upper,two_weights _ e.lower] at h
  have sx : insert x A ⊆ insert x B := insert_subset_insert x e.sub.1
  have z := atRow_nonneg b.mass B
  have l : atRow r w A ≤ atRow r w B + atRow r w (insert x B) := by
    obtain ⟨j,d⟩ := mem_traces.mp e.upper
    rw [view] at d
    by_cases q : x ∈ r j
    · have y : r j = insert x B := by rw [← d,insert_erase q]
      exact (b.increasing (e.sub.1.trans (subset_insert _ _)) ⟨j,y⟩).trans
        (le_add_of_nonneg_left z)
    rw [erase_eq_of_notMem q] at d
    exact (b.increasing e.sub.1 ⟨j,d⟩).trans (le_add_of_nonneg_right (atRow_nonneg b.mass _))
  have twin : 0 < atRow r w (insert x A) := by linarith only [l,h]
  obtain ⟨i,eq⟩ := present twin
  have top := lift_top b.table e.upper e.sub.1 i eq
  have d := b.increasing sx top
  refine ⟨by linarith only [h,d,z],twin,top,?_,by linarith only [h,z]⟩
  intro hb
  exact h.not_ge (add_le_add (b.increasing e.sub.1 hb) d)
end
end Frankl
