import Local.Side

/-! The graph on the occupied groups retains the internal path and
four-cycle properties. It need not satisfy an ambient degree condition. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {T : Finset V} {r : V → V → Prop}

structure Wheel (r : V → V → Prop) (T : Finset V) : Prop extends SquarePaths r T,
    LocalTournament r T where
  cover : ∀ x ∈ T, ∃ u ∈ T, r u x

namespace Wheel
variable {x y : V} (h : Wheel r T)
include h

theorem link (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    r x y ∨ r y x ∨ ∃ u ∈ T, r x u ∧ r u y := by
  by_cases e : r x y
  · exact .inl e
  by_cases f : r y x
  · exact .inr (.inl f)
  exact .inr (.inr (h.via x hx y hy (mem_neutral.mpr ⟨hne.symm,e,f⟩)))

theorem escape (hx : x ∈ T) (hy : y ∈ T) (e : r x y) :
    ∃ u ∈ T, r y u ∧ ¬r x u := by
  obtain ⟨u,hu,v,_,ey,euv,evx⟩ := h.sq x hx y hy e
  exact ⟨u,hu,ey,fun ex => h.ht ⟨x,u,v,ex,euv,evx⟩⟩

end Wheel
end
end Triangle
