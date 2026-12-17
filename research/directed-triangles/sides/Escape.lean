import SinkCost

/-! Some cross target has no sink among itself or its successors
in the outgoing group. In particular it starts a two-step path. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

open scoped Classical in
def sinks (r : V → V → Prop) (y : V) :=
  (firstNeighbors r y).filter fun v => ¬∃ w, r y w ∧ r v w

@[simp] theorem mem_sinks {v : V} :
    v ∈ sinks r y ↔ r y v ∧ ¬∃ w, r y w ∧ r v w := by
  simp only [sinks,mem_filter,mem_firstNeighbors]

theorem Single.unguarded (h : Single r x y) (k : Packed r) : ¬Guards r x y (sinks r y) := by
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  have sub : sinks r y ⊆ firstNeighbors r y :=
    fun _ hv => mem_firstNeighbors.mpr (mem_sinks.mp hv).1
  have zp (v) (hv : v ∈ sinks r y) : localOut r y v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    exact (mem_sinks.mp hv).2 ⟨u,(mem_localOut.mp hu).symm⟩
  have z : (∑ v ∈ sinks r y, weight p (localOut r y v)) = 0 := by
    exact sum_eq_zero fun v hv => by rw [zp v hv];simp [weight]
  intro hc
  have m := h.outflow k l sub hc
  rw [z] at m
  obtain ⟨g,b,_⟩ := h.arithmetic k l
  have le : weight p (sinks r y) ≤ weight p (firstNeighbors r y) :=
    sum_le_sum_of_subset_of_nonneg sub fun i _ _ => (l.left i).le
  have := l.pos
  omega

def Escape (r : V → V → Prop) (x y : V) : Prop :=
  ∃ i u v w, r i x ∧ r i u ∧ r y u ∧ r y v ∧ r y w ∧ r u v ∧ r v w ∧
    (∀ z, r y z → r u z → ∃ t, r y t ∧ r z t)

theorem Single.escape (h : Single r x y) (k : Packed r) : Escape r x y := by
  have hn := h.unguarded k
  unfold Guards at hn
  push Not at hn
  obtain ⟨i,ix,u,yu,iu,miss⟩ := hn
  have out (z) (yz : r y z) (e : u = z ∨ r u z) : ∃ t, r y t ∧ r z t := by
    by_contra n
    have b := miss z (mem_sinks.mpr ⟨yz,n⟩)
    tauto
  obtain ⟨v,yv,uv⟩ := out u yu (.inl rfl)
  obtain ⟨w,yw,vw⟩ := out v yv (.inr uv)
  exact ⟨i,u,v,w,ix,iu,yu,yv,yw,uv,vw,fun z yz uz => out z yz (.inr uz)⟩

theorem Escape.triple (h : Escape r x y) (hr : IsOriented r) :
    3 ≤ (firstNeighbors r y).card := by
  classical
  obtain ⟨_,u,v,w,_,_,yu,yv,yw,uv,vw,_⟩ := h
  have sub : ({u,v,w} : Finset V) ⊆ firstNeighbors r y := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    apply mem_firstNeighbors.mpr
    rcases ht with rfl|rfl|rfl <;> assumption
  have t := card_le_card sub
  simpa [different hr uv,apart hr uv vw,different hr vw] using t

end
end Triangle.Strict
