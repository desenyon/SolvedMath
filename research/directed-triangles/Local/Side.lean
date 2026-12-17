import Local.Trap

/-! On the internal graph, completeness of every out-neighborhood
forces completeness of every in-neighborhood. Reverse the edges to
obtain the converse. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.SquarePaths
noncomputable section
variable {V : Type*} [Fintype V] {T U : Finset V} {r : V → V → Prop}
  {z : V} (k : SquarePaths r T)
include k

theorem no_sinkless (h : OutTournaments r T) (hz : z ∈ T)
    (hs : U ⊆ leftRows r T z) (hu : U.Nonempty)
    (hnext : ∀ v ∈ U, ∃ w ∈ U, r v w) : False := by
  classical
  let A := (leftRows r T z).filter fun v => ∃ w ∈ U, r v w
  have hsub : U ⊆ A := fun v hv => mem_filter.mpr ⟨hs hv,hnext v hv⟩
  refine k.no_trap h hz (show A ⊆ leftRows r T z from filter_subset _ _)
    (hu.mono hsub) ?_
  intro v hv
  obtain ⟨hvt,hev⟩ := mem_filter.mp hv
  obtain ⟨y,hy,evy⟩ := hev
  obtain ⟨hyt,eyz⟩ := mem_left.mp (hs hy)
  obtain ⟨hvt,evz⟩ := mem_left.mp hvt
  have hy' := mem_right.mpr (show y ∈ T ∧ r v y from ⟨hyt,evy⟩)
  obtain ⟨u,hf⟩ := (h v hvt).source k.hr k.ht ⟨y,hy'⟩
  refine ⟨u,?_,hf⟩
  by_cases eq : y = u
  · exact eq ▸ hsub hy
  have euy := hf.2 y hy' eq
  have hne : z ≠ u := by rintro rfl;exact k.hr.asymmetric eyz euy
  have euz := hf.2 z (mem_right.mpr ⟨hz,evz⟩) hne
  exact mem_filter.mpr ⟨mem_left.mpr ⟨(mem_right.mp hf.1).1,euz⟩,y,hy,euy⟩

theorem before (h : OutTournaments r T) (hz : z ∈ T) : CompleteOn r (leftRows r T z) := by
  classical
  intro x hx y hy hne
  obtain ⟨hxt,exz⟩ := mem_left.mp hx
  obtain ⟨hyt,eyz⟩ := mem_left.mp hy
  by_contra hn
  have hxy : y ∈ neutral r x := mem_neutral.mpr ⟨hne.symm,not_or.mp hn⟩
  obtain ⟨u,hu,exu,euy⟩ := k.via x hxt y hyt hxy
  obtain ⟨v,hv,eyv,evx⟩ := k.via y hyt x hxt (neutral_swap hxy)
  have euz := (h x hxt u (mem_right.mpr ⟨hu,exu⟩) z (mem_right.mpr ⟨hz,exz⟩)
    (apart k.hr euy eyz)).resolve_right (fun ezu => k.ht ⟨u,y,z,euy,eyz,ezu⟩)
  have evz := (h y hyt v (mem_right.mpr ⟨hv,eyv⟩) z (mem_right.mpr ⟨hz,eyz⟩)
    (apart k.hr evx exz)).resolve_right (fun ezv => k.ht ⟨v,x,z,evx,exz,ezv⟩)
  have hs : ({x,u,y,v} : Finset V) ⊆ leftRows r T z :=
    insert_subset hx (insert_subset (mem_left.mpr ⟨hu,euz⟩)
      (insert_subset hy (singleton_subset_iff.mpr (mem_left.mpr ⟨hv,evz⟩))))
  refine k.no_sinkless h hz hs ⟨x,by simp⟩ ?_
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨u,by simp,exu⟩
  · exact ⟨y,by simp,euy⟩
  · exact ⟨v,by simp,eyv⟩
  · exact ⟨x,by simp,evx⟩

theorem reverse : SquarePaths (fun x y => r y x) T := by
  refine ⟨reverse_oriented k.hr,reverse_free k.ht,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨u,hu,v,hv,e₁,e₂,e₃⟩ := k.sq y hy x hx e
    exact ⟨v,hv,u,hu,e₃,e₂,e₁⟩
  intro x hx y hy hxy
  obtain ⟨hne,e₁,e₂⟩ := mem_neutral.mp hxy
  obtain ⟨u,hu,eyu,eux⟩ := k.via y hy x hx (mem_neutral.mpr ⟨hne.symm,e₁,e₂⟩)
  exact ⟨u,hu,eux,eyu⟩

theorem after (h : ∀ v ∈ T, CompleteOn r (leftRows r T v)) (hz : z ∈ T) :
    CompleteOn r (rightRows r T z) := by
  have hrev : OutTournaments (fun a b => r b a) T := by
    intro x hx u hu v hv hne
    exact (h x hx u hu v hv hne).symm
  intro u hu v hv hne
  exact (k.reverse.before hrev hz u hu v hv hne).symm

end
end Triangle.SquarePaths
