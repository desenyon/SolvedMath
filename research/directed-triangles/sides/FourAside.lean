import ManyTargets

/-! At least four vertices on each side. This counts the vertices
after deletion of the two endpoints. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

theorem Single.four_out (h : Single r x y) (k : Packed r) :
    4 ≤ (firstNeighbors r y).card := by
  classical
  by_contra! small
  obtain ⟨i,u,v,w,ix,iu,yu,yv,yw,uv,vw,away⟩ := h.escape k
  have sub : ({u,v,w} : Finset V) ⊆ firstNeighbors r y := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    apply mem_firstNeighbors.mpr
    rcases ht with rfl|rfl|rfl <;> assumption
  have c : ({u,v,w} : Finset V).card = 3 := by
    simp [different k.oriented uv,apart k.oriented uv vw,different k.oriented vw]
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cases (t) (yt : r y t) : t = u ∨ t = v ∨ t = w := by
    have e := mem_firstNeighbors.mpr yt
    rwa [← eq,mem_insert,mem_insert,mem_singleton] at e
  have sw : w ∈ sinks r y := by
    refine mem_sinks.mpr ⟨yw,?_⟩
    rintro ⟨t,yt,wt⟩
    rcases cases t yt with rfl|rfl|rfl
    · exact k.free ⟨_,_,_,uv,vw,wt⟩
    · exact k.oriented.asymmetric vw wt
    exact k.oriented.loopless _ wt
  have ou : Outside r x y (sinks r y) u := by
    refine ⟨yu,⟨i,ix,iu⟩,?_⟩
    intro t ht
    obtain ⟨yt,endpt⟩ := mem_sinks.mp ht
    exact ⟨fun e => endpt ⟨v,yv,e ▸ uv⟩,fun ut => endpt (away t yt ut)⟩
  obtain ⟨t,ot,ne⟩ := h.no_unique k ⟨w,sw⟩ ou
  have a := ot.2.2 w sw
  rcases cases t ot.1 with e|e|e
  · exact ne e
  · exact a.2 (e.symm ▸ vw)
  exact a.1 e

theorem Single.four_in (h : Single r x y) (k : Packed r) :
    4 ≤ (incoming r x).card := (h.flip k).four_out k.reverse

theorem Single.ten (h : Single r x y) (k : Packed r) : 10 ≤ Fintype.card V := by
  classical
  have a := h.four_out k
  have b := h.four_in k
  have e : firstNeighbors r y = neutral r x := by ext i;rw [mem_firstNeighbors,h.targets k]
  rw [e] at a
  have p := Triangle.partition k.oriented x
  have := k.good.out x
  omega

end
end Triangle.Strict
