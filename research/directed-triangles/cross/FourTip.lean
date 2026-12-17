import JointSets

/-! Under the temporary assumption that U has order four, the two
distinct predecessors found by Single.fork point to a vertex which
must itself send to the remaining vertex. Only one arc is optional. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u v w z : V}

structure Tip (r : V → V → Prop) (y u v w z : V) : Prop where
  cover : firstNeighbors r y = {u,v,w,z}
  uv : u ≠ v
  uw : r u w
  vw : r v w
  wz : r w z
  vu : ¬r v u
  uz : ¬r u z
  vz : ¬r v z

theorem Single.two_away (h : Single r x y) (k : Packed r) (ne : (sinks r y).Nonempty) :
    ∃ i j, Outside r x y (sinks r y) i ∧ Outside r x y (sinks r y) j ∧ i ≠ j := by
  have hn := h.unguarded k
  unfold Guards at hn
  push Not at hn
  obtain ⟨t,tx,i,yi,ti,avoid⟩ := hn
  have oi : Outside r x y (sinks r y) i := ⟨yi,⟨t,tx,ti⟩,avoid⟩
  obtain ⟨j,oj,e⟩ := h.no_unique k ne oi
  exact ⟨i,j,oi,oj,e.symm⟩

theorem Single.tip (h : Single r x y) (k : Packed r)
    (n : (firstNeighbors r y).card = 4) : ∃ u v w z, Tip r y u v w z := by
  obtain ⟨w,hw,m⟩ := h.fork k
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq m
  have sorted : ∃ u v, A = {u,v} ∧ ¬r v u := by
    obtain ⟨i,j,_,e⟩ := card_eq_two.mp sz
    by_cases ji : r j i
    · exact ⟨j,i,e.trans (pair_comm i j),k.oriented.asymmetric ji⟩
    exact ⟨i,j,e,ji⟩
  obtain ⟨u,v,e,vu⟩ := sorted
  have uv : u ≠ v := by intro he; simp [e,he] at sz
  obtain ⟨hu,uw⟩ := mem_filter.mp (sub (show u ∈ A by simp [e]))
  obtain ⟨hv,vw⟩ := mem_filter.mp (sub (show v ∈ A by simp [e]))
  have small : ({u,v,w} : Finset V) ⊆ firstNeighbors r y := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have three : ({u,v,w} : Finset V).card = 3 := by
    simp [uv,different k.oriented uw,different k.oriented vw]
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (firstNeighbors r y \ {u,v,w}).card = 1 by
    rw [card_sdiff_of_subset small,n,three])
  have cases (i) (yi : r y i) : i = u ∨ i = v ∨ i = w ∨ i = z := by
    by_cases q : i ∈ ({u,v,w} : Finset V)
    · simp only [mem_insert,mem_singleton] at q
      rcases q with e|e|e <;> simp [e]
    have m : i ∈ firstNeighbors r y \ {u,v,w} := mem_sdiff.mpr ⟨mem_firstNeighbors.mpr yi,q⟩
    rw [hz,mem_singleton] at m
    simp [m]
  have yz := (mem_sdiff.mp (show z ∈ firstNeighbors r y \ {u,v,w} by rw [hz];simp)).1
  have all : firstNeighbors r y = {u,v,w,z} := by
    ext i
    simp only [mem_insert,mem_singleton]
    refine ⟨fun t => cases i (mem_firstNeighbors.mp t),?_⟩
    rintro (rfl|rfl|rfl|rfl) <;> assumption
  have wz : r w z := by
    by_contra no
    have sw : w ∈ sinks r y := by
      refine mem_sinks.mpr ⟨mem_firstNeighbors.mp hw,?_⟩
      rintro ⟨t,yt,wt⟩
      rcases cases t yt with rfl|rfl|rfl|rfl
      · exact k.oriented.asymmetric uw wt
      · exact k.oriented.asymmetric vw wt
      · exact k.oriented.loopless _ wt
      exact no wt
    obtain ⟨i,j,oi,oj,ij⟩ := h.two_away k ⟨w,sw⟩
    have only (t) (o : Outside r x y (sinks r y) t) : t = z := by
      obtain ⟨tw,miss⟩ := o.2.2 w sw
      rcases cases t o.1 with rfl|rfl|rfl|hz'
      · exact (miss uw).elim
      · exact (miss vw).elim
      · exact (tw rfl).elim
      exact hz'
    exact ij ((only i oi).trans (only j oj).symm)
  have zs : z ∈ sinks r y := by
    refine mem_sinks.mpr ⟨mem_firstNeighbors.mp yz,?_⟩
    rintro ⟨t,yt,zt⟩
    rcases cases t yt with rfl|rfl|rfl|rfl
    · exact k.free ⟨_,_,_,uw,wz,zt⟩
    · exact k.free ⟨_,_,_,vw,wz,zt⟩
    · exact k.oriented.asymmetric wz zt
    exact k.oriented.loopless _ zt
  have sides (t) (o : Outside r x y (sinks r y) t) : t = u ∨ t = v := by
    obtain ⟨tz,miss⟩ := o.2.2 z zs
    rcases cases t o.1 with e|e|rfl|rfl
    · exact .inl e
    · exact .inr e
    · exact (miss wz).elim
    exact (tz rfl).elim
  obtain ⟨i,j,oi,oj,ij⟩ := h.two_away k ⟨z,zs⟩
  have a := (oi.2.2 z zs).2
  have b := (oj.2.2 z zs).2
  have bounds : ¬r u z ∧ ¬r v z := by
    rcases sides i oi with e|e <;> rcases sides j oj with f|f
    · exact (ij (e.trans f.symm)).elim
    · exact ⟨e ▸ a,f ▸ b⟩
    · exact ⟨f ▸ b,e ▸ a⟩
    exact (ij (e.trans f.symm)).elim
  exact ⟨u,v,w,z,all,uv,uw,vw,wz,vu,bounds.1,bounds.2⟩

end
end Triangle.Strict
