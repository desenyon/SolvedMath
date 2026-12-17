import Size

/-! Combine the new algebraic and combinatorial restrictions.
The final statement deliberately keeps the original conjecture
separate from the reduced one. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

structure FinalClass (r : V → V → Prop) : Prop extends Candidate r where
  triple : HasShortcut r univ
  size : 8 ≤ Fintype.card V

theorem Packed.finalClass (k : Packed r) : FinalClass r := by
  have tr := shortcut k.oriented k.free k.good
  have s : Shape r univ := ⟨k.paths,rfl,k.prime,tr,k.forks.1,k.reflects⟩
  exact ⟨k.candidate,tr,by simpa using s.eight⟩

def FinalCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    FinalClass r → HasTriangle r

theorem triangle_iff_final : TriangleCase ↔ FinalCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s k => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.finalClass)

theorem small_infeasible (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hs : Fintype.card V ≤ 7) : ¬Feasible r := by
  classical
  intro hf
  have hn : ¬WeightedCase := fun h => ht (h V r hr hf)
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  have := k.small V r ⟨hr,ht,hf⟩
  have := k.finalClass.size
  omega

end
end Triangle.Strict
