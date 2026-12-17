import Seven.Eight

/-! For minimum indegree at least d−1, eight critical vertices are
necessary in any triangle-free example. The same conclusion holds
after any allowed sequence of residual-set deletions. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {r : V → V → Prop} {d : ℕ}
  {U : Finset V} (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
  (ho : ∀ u, d ≤ (firstNeighbors r u).card) (hi : ∀ u, d ≤ (incoming r u).card + 1)
include hr hn ho hi

theorem eight_remaining [DecidableEq V] (ht : ¬HasTriangle r) (rem : Remaining r d U) :
    Fintype.card V = 3*d ∧ 8 ≤ U.card ∧
      ∃ T ⊆ U, 8 ≤ T.card ∧ HasShortcut r T ∧ SquareCore r d T := by
  obtain ⟨he,T,hT,hsub,S,hs,q,h⟩ := residual_core hr ht hn ho hi
  have hin := rem.retains hT hsub
  have hm (v : V) : 0 ≤ margin r v := by
    have := margin_bounds hr hn (ho v)
    have := hi v
    omega
  have hz := hT.tight hr ht hm
  have k : SquareCore r d T := by
    refine ⟨hr,ht,he,ho,hi,?_,hT.squares hr ht hz hsub,
      fun _ hv _ ha => hT.reaches hr ht hz hv ha,hT.balanced hr ht hm,?_⟩
    · intro v hv
      have hdeg := (mem_critical.mp (hsub hv)).1
      have hzero := hz v hv
      unfold margin at hzero
      exact ⟨hdeg,by omega⟩
    intro v
    obtain ⟨u,hu,e⟩ := h.cover v
    exact ⟨u,hs hu,e⟩
  have tr : HasShortcut r T := by
    obtain ⟨a,ha,b,hb,c,hc,htr⟩ := h.triple
    exact ⟨a,hs ha,b,hs hb,c,hs hc,htr⟩
  have h8 := k.eight tr
  exact ⟨he,h8.trans (card_le_card hin),T,hin,h8,tr,k⟩

theorem eight_critical (ht : ¬HasTriangle r) :
    Fintype.card V = 3*d ∧ 8 ≤ (critical r d).card := by
  classical
  have h := eight_remaining hr hn ho hi ht .start
  exact ⟨h.1,h.2.1⟩

theorem triangle_of_seven_critical (h : (critical r d).card ≤ 7) :
    HasTriangle r := by
  by_contra ht
  have := (eight_critical hr hn ho hi ht).2
  omega

theorem triangle_of_seven_exceptions (h : (Low r d).card ≤ 7) : HasTriangle r := by
  apply triangle_of_seven_critical hr hn ho hi
  have hsub : critical r d ⊆ Low r d := by
    intro v hv
    have := (mem_critical.mp hv).2
    exact mem_low.mpr (by omega)
  exact (card_le_card hsub).trans h

end
end Triangle
