import WideProof
import ThinProof

/-! No minimum weighted obstruction with maximized arcs has order
at most ten. The reduction leaves all larger orders open. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

theorem Packed.eleven (k : Packed r) : 11 ≤ Fintype.card V := by
  have := k.ten
  by_contra! low
  have n : Fintype.card V = 10 := by omega
  by_cases p : ∃ x y, Single r x y
  · obtain ⟨x,y,h⟩ := p
    obtain ⟨b⟩ := Tenth.thin k n h
    exact Tenth.thin_impossible b
  push Not at p
  obtain ⟨b⟩ := Tenth.wide k n p
  exact Tenth.wide_impossible b

theorem ten_infeasible (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 10) : ¬Feasible r := by
  classical
  intro hf
  have hn : ¬WeightedCase := fun h => ht (h V r hr hf)
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  have := k.small V r ⟨hr,ht,hf⟩
  have := k.eleven
  omega

theorem ten_bound (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 10) (w : V → ℤ) (hw : ∀ i, 0 < w i) :
    ∃ v, 3*(∑ u ∈ firstNeighbors r v, w u) + w v ≤ ∑ u, w u := by
  by_contra! h
  apply ten_infeasible hr ht hs
  exact ⟨w,hw,fun v => by rw [formula];exact sub_pos.mpr (h v)⟩

def ElevenCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    11 ≤ Fintype.card V → FinalClass r → Limits r → Limits (rev r) → HasTriangle r

theorem triangle_iff_eleven : TriangleCase ↔ ElevenCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.eleven k.finalClass k.limits k.reverse.limits)

end
end Triangle.Strict
