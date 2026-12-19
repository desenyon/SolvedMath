import ProofEleven
import LabelMax
import Successors

/-!
A packed weighted obstruction must have at least twelve vertices.
Minimization transfers the obstruction bound to all triangle-free
orientations of order at most eleven and all positive integer weights.
The remaining orders retain the structural restrictions on both
orientations of a minimal obstruction.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

theorem Packed.twelve (k : Packed r) : 12 ≤ Fintype.card V := by
  have := k.eleven
  by_contra! low
  have n : Fintype.card V = 11 := by omega
  obtain ⟨b⟩ := Order11.labelMax k n
  exact Order11.impossible b

theorem eleven_infeasible (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 11) : ¬Feasible r := by
  intro hf
  have hn : ¬WeightedCase := fun h => ht (h V r hr hf)
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  have := k.small V r ⟨hr,ht,hf⟩
  have := k.twelve
  omega

theorem eleven_bound (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 11) (w : V → ℤ) (hw : ∀ i, 0 < w i) :
    ∃ v, 3*(∑ u ∈ firstNeighbors r v, w u) + w v ≤ ∑ u, w u := by
  by_contra! h
  apply eleven_infeasible hr ht hs
  exact ⟨w,hw,fun v => by rw [formula];exact sub_pos.mpr (h v)⟩

def TwelveCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    12 ≤ Fintype.card V → FinalClass r → SideLimits r → SideLimits (rev r) → HasTriangle r

theorem triangle_iff_twelve : TriangleCase ↔ TwelveCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.twelve k.finalClass k.side_limits k.reverse.side_limits)

end
end Triangle.Strict
