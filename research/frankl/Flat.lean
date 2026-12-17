import PairGap

/-! Total variation along single-coordinate steps is bounded in terms
of the excess over three sevenths. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {a : ℝ}

def Capped (r : X → Finset V) (w : X → ℝ) (a : ℝ) : Prop :=
  ∀ x ∈ ground r, freq r w x ≤ a

def Flat (r : X → Finset V) (w : X → ℝ) : Prop :=
  ∀ (i j : X) (x : V), r j = insert x (r i) → w i = w j

theorem Least.variation_bound (b : Least r w) (c : Capped r w a) (hx : x ∈ ground r) :
    a - freq r w x + variation r w x ≤ 7*a - 3*size w := by
  obtain ⟨y,hy,z,hz,t⟩ := b.pair_bound hx
  linarith only [t,c y (mem_erase.mp hy).2,c z (mem_erase.mp hz).2]

theorem variation_nonneg (r : X → Finset V) (w : X → ℝ) (x : V) :
    0 ≤ variation r w x := sum_nonneg fun i _ => pairGap_nonneg w i

theorem Rows.step (b : Rows r w) {i j : X} (h : r j = insert x (r i)) :
    w j - w i ≤ variation r w x := by
  by_cases hx : x ∈ r i
  · rw [insert_eq_of_mem hx] at h
    rw [b.table.inj h,sub_self]
    exact variation_nonneg r w x
  let v : Views r x := ⟨r i,mem_traces.mpr ⟨i,by rw [view,erase_eq_of_notMem hx]⟩⟩
  have o : Original r x v := ⟨i,rfl⟩
  refine le_trans ?_ (gap_bound w v)
  have l : lowerAt r w x v = w i := b.table.at_present w i
  have u : upperAt r w x v = w j := by
    change atRow r w (insert x (r i)) = w j
    rw [← h,b.table.at_present]
  rw [pairGap,ite_eq_left o,cheap,l,u]
  exact sub_le_sub_left (min_le_left _ _) _

theorem Least.step_bound (b : Least r w) (c : Capped r w a) {i j : X}
    (h : r j = insert x (r i)) :
    w j - w i + (a - freq r w x) ≤ 7*a - 3*size w := by
  have hx : x ∈ ground r := row_sub r j (by rw [h];exact mem_insert_self _ _)
  linarith only [b.variation_bound c hx,b.rows.step h]

theorem Boundary.flat (b : Boundary r w) : Flat r w := by
  intro i j x h
  have c : Capped r w (3 * size w / 7) := fun y hy => by linarith only [b.cap y hy]
  have hx : x ∈ ground r := row_sub r j (by rw [h];exact mem_insert_self _ _)
  have ij : r i ⊆ r j := by rw [h];exact subset_insert _ _
  exact le_antisymm (b.mass.inc ij) (by linarith only [b.step_bound c h,c x hx])

theorem Boundary.top_tie (b : Boundary r w) (hx : x ∈ ground r) :
    atRow r w (kept r x) = atRow r w (ground r) := by
  obtain ⟨i,hi⟩ := b.coatom (b.minimal hx)
  obtain ⟨j,hj⟩ := b.table.top
  have e := b.flat i j x (by rw [hi,hj,kept,insert_erase hx])
  rw [← hi,← hj,b.table.at_present,b.table.at_present]
  exact e
end
end Frankl
