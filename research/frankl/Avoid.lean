import Bottom

/-! A second gain from the minimum on the x-free test family.
At equality every coordinate is avoided by a light nonempty row
that has no copy with that coordinate adjoined. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {a d : ℝ}

theorem Failure.paired_empty (b : Failure r w) (t : Table (lowerRow r x))
    (hx : x ∈ ground r) :
    atRow (lowerRow r x) (pairedTest r w x) ∅ = atRow r w ∅ := by
  have u : atRow r w (insert x ∅) = 0 := by
    refine le_antisymm (le_of_not_gt (fun e => b.no_single hx (present e))) (atRow_nonneg b.mass _)
  by_cases k : ∃ i, lowerRow r x i = ∅
  · obtain ⟨i,e⟩ := k
    conv => lhs; rhs; rw [← e]
    rw [t.at_present]
    change lowerAt r w x i.val + upperAt r w x i.val + cheap r w x i.val = _
    change i.val.val = ∅ at e
    rw [cheap,lowerAt,upperAt,e,u,min_eq_right (atRow_nonneg b.mass _),add_zero,add_zero]
  have no : ¬∃ i, r i = ∅ := fun g => k (lower_iff.mpr ⟨g,notMem_empty _⟩)
  push Not at k no
  simp [atRow,fun i => (k i).ne_empty,fun i => (no i).ne_empty]

theorem Least.paired_bottom (b : Least r w) (hx : x ∈ ground r) :
    ∃ d, Bottom (lowerRow r x) (pairedTest r w x) d := by
  have t := b.lower_table hx
  have a : Rows (lowerRow r x) (pairedTest r w x) := ⟨t,b.rows.paired_mass x⟩
  obtain ⟨i,_,n,_,p,_⟩ := b.twins hx
  obtain ⟨j,e⟩ := lower_iff.mpr (show (∃ k, r k = r i) ∧ x ∉ r i from ⟨⟨i,rfl⟩,n⟩)
  have q : 0 < lowerAt r w x j.val := by
    change j.val.val = r i at e
    rwa [lowerAt,e,b.table.at_present]
  have z : 0 ≤ upperAt r w x j.val := atRow_nonneg b.mass _
  have f : 0 < pairedTest r w x j :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg q z) (le_min q.le z)
  have g := a.increasing (row_sub (lowerRow r x) j) t.top
  rw [t.at_present] at g
  exact a.bottom (f.trans_le g)

theorem Least.avoid_bound (b : Least r w) (c : Capped r w a) (hx : x ∈ ground r)
    (h : Bottom (lowerRow r x) (pairedTest r w x) d) :
    a - freq r w x + variation r w x + (d - atRow r w ∅) ≤ 7*a - 3*size w := by
  have t := b.lower_table hx
  have s := lower_ground r x
  have g : Rows (lowerRow r x) (pairedTest r w x) := ⟨t,b.rows.paired_mass x⟩
  obtain ⟨y,hy,e⟩ := b.smaller_pad g
    ((card_le_card s).trans_lt (card_lt_card (erase_ssubset hx))) h
  rw [b.paired_empty t hx] at e
  obtain ⟨z,hz,k⟩ := b.arbitrary hx (b.rows.paired_ok x y)
  linarith only [e,k,paired_sum b.mass (s hy),c y (mem_erase.mp (s hy)).2,
    c z (mem_erase.mp hz).2]

def Avoids (r : X → Finset V) (w : X → ℝ) (x : V) : Prop :=
  ∃ i, r i ≠ ∅ ∧ x ∉ r i ∧ w i = atRow r w ∅ ∧ ¬∃ j, r j = insert x (r i)

theorem Boundary.avoids (b : Boundary r w) (hx : x ∈ ground r) : Avoids r w x := by
  obtain ⟨d,h⟩ := b.paired_bottom hx
  have c : Capped r w (3*size w/7) := fun z hz => by linarith only [b.cap z hz]
  have le : d ≤ atRow r w ∅ := by
    linarith only [b.avoid_bound c hx h,c x hx,variation_nonneg r w x]
  obtain ⟨j,hj,e⟩ := h.attained
  obtain ⟨i,hi⟩ := j.property
  have a : lowerAt r w x j.val = w i := by rw [lowerAt,← hi,b.table.at_present]
  have low := b.rows.empty_le i
  have q : 0 ≤ upperAt r w x j.val := atRow_nonneg b.mass _
  have p : 0 ≤ cheap r w x j.val := le_min (atRow_nonneg b.mass _) q
  rw [pairedTest,a] at e
  refine ⟨i,by rw [hi];exact hj.1,by rw [hi];exact missing j.val.property,
    by linarith only [e,le,low,p,q],?_⟩
  rintro ⟨k,hk⟩
  have u : 0 < upperAt r w x j.val := by
    rw [upperAt,← hi,← hk,b.table.at_present]
    exact b.all_pos k
  linarith only [u,p,low,e,le]
end
end Frankl
