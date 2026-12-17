import SixSide
import Merged

/-! The order-eleven reduction still needs an unrestricted proof. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section

def SideCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    11 ≤ Fintype.card V → FinalClass r → SideLimits r → SideLimits (rev r) → HasTriangle r

theorem triangle_iff_side : TriangleCase ↔ SideCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.eleven k.finalClass k.side_limits k.reverse.side_limits)

end
end Triangle.Strict
