import Refutation

/-! The order-nine exclusion and the unrestricted reduction. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

theorem Packed.ten (k : Packed r) : 10 ≤ Fintype.card V := by
  have := k.nine
  by_contra! low
  obtain ⟨b⟩ := Nine.anchor k (by omega)
  exact Nine.impossible b

theorem nine_infeasible (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 9) : ¬Feasible r := by
  classical
  intro hf
  have hn : ¬WeightedCase := fun h => ht (h V r hr hf)
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  have := k.small V r ⟨hr,ht,hf⟩
  have := k.ten
  omega

theorem nine_bound (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 9) (w : V → ℤ) (hw : ∀ i, 0 < w i) :
    ∃ v, 3*(∑ u ∈ firstNeighbors r v, w u) + w v ≤ ∑ u, w u := by
  by_contra! h
  apply nine_infeasible hr ht hs
  exact ⟨w,hw,fun v => by rw [formula];exact sub_pos.mpr (h v)⟩

def TenCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    10 ≤ Fintype.card V → FinalClass r → Limits r → Limits (rev r) → HasTriangle r

theorem triangle_iff_ten : TriangleCase ↔ TenCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.ten k.finalClass k.limits k.reverse.limits)

end
end Triangle.Strict
