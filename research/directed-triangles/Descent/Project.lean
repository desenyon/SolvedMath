import Descent.Smaller

/-! Project squares and two-step paths to the graph of nonempty groups. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}


namespace Projection
variable (m : Projection r d T g s S) (ht : ¬HasTriangle s)
include m ht

theorem paths : SquarePaths s S := by
  have hr := m.oriented
  have c := m.core
  refine ⟨hr,ht,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨x,hx⟩ := m.onto i hi
    obtain ⟨y,hy⟩ := m.onto j hj
    have exy := m.down hx hy e
    obtain ⟨hxt,rfl⟩ := mem_part.mp hx
    obtain ⟨hyt,rfl⟩ := mem_part.mp hy
    obtain ⟨u,hu,v,hv,eyu,euv,evx⟩ := c.sq x hxt y hyt exy
    have k := cycle_labels hr ht (.inr e) (m.up hyt hu eyu) (m.up hu hv euv) (m.up hv hxt evx)
    exact ⟨g u,m.group u hu,g v,m.group v hv,(k.resolve_left fun eq =>
      different hr e eq.1).2⟩
  intro i hi j hj hn
  obtain ⟨x,hx⟩ := m.onto i hi
  obtain ⟨y,hy⟩ := m.onto j hj
  obtain ⟨hxt,rfl⟩ := mem_part.mp hx
  obtain ⟨hyt,rfl⟩ := mem_part.mp hy
  obtain ⟨hne,e,f⟩ := mem_neutral.mp hn
  have hxy : y ∈ neutral r x := mem_neutral.mpr
    ⟨fun k => hne (congrArg g k),mt (m.cross _ hxt _ hyt hne.symm).mp e,
      mt (m.cross _ hyt _ hxt hne).mp f⟩
  obtain ⟨u,hu,exu,euy⟩ := c.reach x hxt y hxy
  have k := m.up hxt hu exu
  have l := m.up hu hyt euy
  exact ⟨g u,m.group u hu,by grind only⟩

theorem cover (h2 : 2 ≤ S.card) (hi : i ∈ S) : ∃ j ∈ S, s j i := by
  classical
  have np : ¬S ⊆ {i} := fun sub => by
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨x,hj,hx⟩ := not_subset.mp np
  have hn : x ≠ i := fun e => hx (mem_singleton.mpr e)
  have k := m.paths ht
  by_cases e : s x i
  · exact ⟨x,hj,e⟩
  by_cases f : s i x
  · obtain ⟨_,_,u,hu,_,_,eu⟩ := k.sq i hi x hj f
    exact ⟨u,hu,eu⟩
  obtain ⟨u,hu,_,eu⟩ := k.via _ hj _ hi (mem_neutral.mpr ⟨hn.symm,e,f⟩)
  exact ⟨u,hu,eu⟩

theorem smaller (h2 : 2 ≤ S.card)
    (hc : OutTournaments s S ∨ ∀ i ∈ S, CompleteOn s (leftRows s S i)) : Smaller r := by
  have k := m.paths ht
  have hl : LocalTournament s S := by
    rcases hc with hc|hc
    · exact ⟨fun _ hi => k.before hc hi,hc⟩
    exact ⟨hc,fun _ hi => k.after hc hi⟩
  have b : Bundle r d T g s S :=
    ⟨m,⟨k,hl,fun _ hi => m.cover ht h2 hi⟩⟩
  obtain ⟨q,Q,h⟩ := b.load
  exact h.smaller

end Projection

end
end Triangle
