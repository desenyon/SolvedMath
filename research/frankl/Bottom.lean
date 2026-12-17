import Pad

/-! A lower bound that charges a missing or underweight empty row.
A version for smaller tables will also apply to tight test families. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X Y : Type} [DecidableEq V] [Fintype X] [Fintype Y] {r : X → Finset V}
    {w : X → ℝ} {s : Y → Finset V} {u : Y → ℝ} {d : ℝ}

theorem Rows.empty_le (b : Rows r w) (i : X) :
    atRow r w ∅ ≤ w i := by
  have z := b.increasing (empty_subset (r i)) ⟨i,rfl⟩
  rwa [b.table.at_present] at z

theorem Rows.bottom_le (b : Rows r w) (h : Bottom r w d) : atRow r w ∅ ≤ d := by
  obtain ⟨i,_,rfl⟩ := h.attained
  exact b.empty_le i

theorem Least.pad (b : Least r w) (h : Bottom r w d) :
    Least (padded r w) (padMass r w d) := by
  refine ⟨⟨b.rows.pad_table h,b.rows.pad_mass h,?_⟩,
    fun m p => (card_le_card (pad_sub r w)).trans (b.least m p)⟩
  intro x hx
  have a := b.rare x (pad_sub r w hx)
  rw [score_freq] at a ⊢
  rw [pad_freq b.mass,pad_size b.mass]
  linarith only [a,b.rows.bottom_le h]

theorem Least.bottom_bound (b : Least r w) (h : Bottom r w d) :
    ∃ x ∈ ground r, 3 * (size w + d - atRow r w ∅) ≤ 7 * freq r w x := by
  obtain ⟨x,hx,e⟩ := (b.pad h).three_sevenths
  rw [pad_freq b.mass,pad_size b.mass] at e
  exact ⟨x,pad_sub r w hx,e⟩

theorem Boundary.empty_eq (b : Boundary r w) (h : Bottom r w d) :
    atRow r w ∅ = d := by
  obtain ⟨x,hx,e⟩ := b.bottom_bound h
  exact le_antisymm (b.rows.bottom_le h) (by linarith only [e,b.cap x hx])

theorem Boundary.empty_pos (b : Boundary r w) : 0 < atRow r w ∅ := by
  obtain ⟨d,h⟩ := b.rows.bottom b.top_positive
  rw [b.empty_eq h]
  exact h.pos

theorem Boundary.all_pos (b : Boundary r w) (i : X) : 0 < w i :=
  b.empty_pos.trans_le (b.rows.empty_le i)

theorem Least.smaller_pad (b : Least r w) (a : Rows s u)
    (small : (ground s).card < (ground r).card) (h : Bottom s u d) :
    ∃ y ∈ ground s, d - atRow s u ∅ ≤ score s u y := by
  have t := a.pad_table h
  obtain ⟨p,c⟩ := b.smaller t ((card_le_card (pad_sub s u)).trans_lt small)
  obtain ⟨y,hy,k⟩ := c.toLaw.pick _ (c.safe _ (a.pad_mass h)) t
  rw [score_freq,pad_freq a.mass,pad_size a.mass] at k
  refine ⟨y,pad_sub s u hy,?_⟩
  rw [score_freq]
  linarith only [k]

theorem Least.smaller_tie (b : Least r w) (a : Rows s u)
    (small : (ground s).card < (ground r).card) (top : 0 < atRow s u (ground s))
    (cap : ∀ y ∈ ground s, score s u y ≤ 0) :
    0 < atRow s u ∅ ∧ ∃ j, s j ≠ ∅ ∧ u j = atRow s u ∅ := by
  obtain ⟨d,h⟩ := a.bottom top
  obtain ⟨y,hy,k⟩ := b.smaller_pad a small h
  have e : atRow s u ∅ = d :=
    le_antisymm (a.bottom_le h) (by linarith only [k,cap y hy])
  rw [e]
  obtain ⟨i,hi,z⟩ := h.attained
  exact ⟨h.pos,i,hi.1,z⟩
end
end Frankl
