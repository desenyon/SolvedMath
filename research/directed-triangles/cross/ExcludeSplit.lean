import SplitCost
import Mathlib.Tactic.Linarith

/-! The two alternatives of the pruning bound both contradict
the weight equations for the split directed cycle. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y t u v w z : V}

set_option maxHeartbeats 1200000 in
theorem Single.no_split (h : Single r x y) (k : Packed r) :
    ¬SplitCycle r y t u v w z := by
  intro g
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  have cover (i) (yi : r y i) : i = t ∨ i ∈ ({u,v,w,z} : Finset V) := by
    have m := mem_firstNeighbors.mpr yi
    rwa [g.cover,mem_insert] at m
  have sub : ({u,v,w,z} : Finset V) ⊆ firstNeighbors r y := by
    rw [g.cover]
    exact subset_insert _ _
  have joint := h.charged k l sub
  obtain ⟨c1,c2⟩ := g.total k (fun i => (l.left i).le) x
  obtain ⟨mass,et,eu,ev,ew,ez⟩ := g.equations h k l
  obtain ⟨eq,_,_,_⟩ := h.arithmetic k l
  have ap := l.pos
  rcases h.prune k l g.members.1 cover with b|b
  · linarith only [ap,b,eq,c1,joint,mass,eu,ev,ew,ez]
  have partialCost := h.bypass k l cover
  have gap := h.side_gap k l
  have pu := l.left u
  have pt := l.left t
  have pv := l.left v
  have pw := l.left w
  linarith only [ap,b,eq,c2,joint,mass,eu,ev,ew,ez,et,gap,partialCost,pu,pt,pv,pw]

end
end Triangle.Strict
