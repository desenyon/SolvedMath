import Seven.Overlap

/-! The restricted relation on residual rows, with the ambient
information needed to rule out small configurations. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {T : Finset V}

structure SquareCore (r : V → V → Prop) (d : ℕ) (T : Finset V) : Prop where
  hr : IsOriented r
  ht : ¬HasTriangle r
  size : Fintype.card V = 3*d
  out : ∀ v, d ≤ (firstNeighbors r v).card
  inc : ∀ v, d ≤ (incoming r v).card + 1
  rows : ∀ v ∈ T, Row r d v
  sq : Squares r T
  reach : ∀ v ∈ T, ∀ z ∈ neutral r v, ∃ u ∈ T, r v u ∧ r u z
  balanced : Balanced r T
  cover : ∀ v, ∃ u ∈ T, r u v

namespace SquareCore
variable (h : SquareCore r d T)
include h

theorem shared {x y z : V} (ex : r x z) (ey : r y z) :
    ∃ w, entry r x w = 0 ∧ entry r y w = 0 := by
  obtain ⟨w,hx,hy⟩ := common_closed h.hr h.ht h.size.le (h.out z) (h.inc x) (h.inc y) ex ey
  exact ⟨w,(zero_col h.hr).mpr hx,(zero_col h.hr).mpr hy⟩

theorem sole {x y : V} (hx : x ∈ T) (hy : y ∈ T) (only : ∀ u ∈ T, r x u → u = y) :
    Disjoint (firstNeighbors r x) (firstNeighbors r y) := by
  have hs : neutral r x ⊆ firstNeighbors r y := by
    intro v hv
    obtain ⟨u,hu,hxu,huv⟩ := h.reach x hx v hv
    exact mem_firstNeighbors.mpr ((only u hu hxu) ▸ huv)
  have he := eq_of_subset_of_card_le hs ((h.rows y hy).1.trans (h.rows x hx).2.symm).le
  rw [← he]
  exact disjoint_left.mpr fun _ hv hn => (mem_neutral.mp hn).2.1 (mem_firstNeighbors.mp hv)

theorem branch {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (e : r x y) (f : r y z) (ox : ∀ u ∈ T, r x u → u = y) (oy : ∀ u ∈ T, r y u → u = z) :
    False := no_chain h.hr h.ht h.size.le h.out h.inc e f (h.sole hx hy ox) (h.sole hy hz oy)

theorem via {x y : V} (hx : x ∈ T) (hne : x ≠ y) :
    r x y ∨ r y x ∨ ∃ u ∈ T, r x u ∧ r u y := by
  by_cases ex : r x y
  · exact .inl ex
  by_cases ey : r y x
  · exact .inr (.inl ey)
  exact .inr (.inr (h.reach x hx y (mem_neutral.mpr ⟨hne.symm,ex,ey⟩)))

theorem escape {x y : V} (hx : x ∈ T) (hy : y ∈ T) (e : r x y) :
    ∃ u ∈ T, r y u ∧ ¬r x u := by
  obtain ⟨u,hu,v,_,ey,euv,evx⟩ := h.sq x hx y hy e
  exact ⟨u,hu,ey,fun ex => h.ht ⟨x,u,v,ex,euv,evx⟩⟩

end SquareCore
end
end Triangle
