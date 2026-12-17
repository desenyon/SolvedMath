import MergeLimits
import Combined

/-! The order-eleven reduction still needs an unrestricted proof. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section

def MergeCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    11 ≤ Fintype.card V → FinalClass r → MergeLimits r → MergeLimits (rev r) → HasTriangle r

theorem triangle_iff_merge : TriangleCase ↔ MergeCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.eleven k.finalClass k.merge_limits k.reverse.merge_limits)

end
end Triangle.Strict
