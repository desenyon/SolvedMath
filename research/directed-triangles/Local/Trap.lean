import Local.Start

/-! A minimum nonempty set closed under first steps must contain
every predecessor of each of its members. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} {T S U : Finset V} {r : V → V → Prop}

def Follows (r : V → V → Prop) (T S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, First r (rightRows r T x) y

structure MinimalWalk (r : V → V → Prop) (T S : Finset V) : Prop where
  subset : S ⊆ T
  ne : S.Nonempty
  follows : Follows r T S
  least : ∀ U ⊆ S, U.Nonempty → Follows r T U → S ⊆ U

theorem minimal_walk (hs : U ⊆ T) (hu : U.Nonempty) (hf : Follows r T U) :
    ∃ S ⊆ U, MinimalWalk r T S := by
  classical
  let C := U.powerset.filter fun A => A.Nonempty ∧ Follows r T A
  obtain ⟨S,hS,hmin⟩ := exists_min_image C Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U),hu,hf⟩⟩
  obtain ⟨hsub,hne,hf⟩ := mem_filter.mp hS
  have hsu := mem_powerset.mp hsub
  refine ⟨S,hsu,hsu.trans hs,hne,hf,?_⟩
  intro A ha hna hfa
  have he := eq_of_subset_of_card_le ha (hmin A
    (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hsu),hna,hfa⟩))
  exact he.symm.subset

theorem MinimalWalk.shared (h : MinimalWalk r T S) {x z : V} (hx : x ∈ S)
    (hz : z ∈ T) (ho : z ∉ S) (e : r x z) : ∀ v ∈ S, r v z := by
  classical
  let A := S ∩ leftRows r T z
  have hf : Follows r T A := by
    intro a ha
    obtain ⟨has,haz⟩ := mem_inter.mp ha
    obtain ⟨b,hb,hf⟩ := h.follows a has
    have ebz := hf.2 z (mem_right.mpr ⟨hz,(mem_left.mp haz).2⟩)
      (fun e => ho (e.symm ▸ hb))
    exact ⟨b,mem_inter.mpr ⟨hb,mem_left.mpr ⟨h.subset hb,ebz⟩⟩,hf⟩
  have hin := h.least A inter_subset_left
    ⟨x,mem_inter.mpr ⟨hx,mem_left.mpr ⟨h.subset hx,e⟩⟩⟩ hf
  exact fun v hv => (mem_left.mp (mem_inter.mp (hin hv)).2).2

variable [Fintype V]

structure SquarePaths (r : V → V → Prop) (T : Finset V) : Prop where
  hr : IsOriented r
  ht : ¬HasTriangle r
  sq : Squares r T
  via : ∀ x ∈ T, ∀ y ∈ T, y ∈ neutral r x → ∃ u ∈ T, r x u ∧ r u y

def OutTournaments (r : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, CompleteOn r (rightRows r T x)

theorem MinimalWalk.predecessor (h : MinimalWalk r T S) (k : SquarePaths r T)
    (hlocal : OutTournaments r T) {x t : V} (hx : x ∈ S) (ht : t ∈ T)
    (e : r t x) : t ∈ S := by
  by_contra hout
  have hn (v : V) (hv : v ∈ S) : ¬r v t :=
    fun evt => k.hr.asymmetric e (h.shared hv ht hout evt x hx)
  have hall (v : V) (hv : v ∈ S) : r t v := by
    by_contra he
    have hm : t ∈ neutral r v :=
      mem_neutral.mpr ⟨fun eq => hout (eq.symm ▸ hv),hn v hv,he⟩
    obtain ⟨u,hu,evu,eut⟩ := k.via v (h.subset hv) t ht hm
    have hu' : u ∉ S := fun hs => hn u hs eut
    exact k.ht ⟨t,x,u,e,h.shared hv hu hu' evu x hx,eut⟩
  have hc : CompleteOn (fun a b => r b a) S := by
    intro a ha b hb hab
    exact (hlocal t ht a (mem_right.mpr ⟨h.subset ha,hall a ha⟩)
      b (mem_right.mpr ⟨h.subset hb,hall b hb⟩) hab).symm
  obtain ⟨v,hv⟩ := hc.source (reverse_oriented k.hr) (reverse_free k.ht) h.ne
  obtain ⟨u,hu,hf⟩ := h.follows v hv.1
  have evu := (mem_right.mp hf.1).2
  exact k.hr.asymmetric evu (hv.2 u hu (different k.hr evu).symm)

theorem SquarePaths.no_trap (k : SquarePaths r T) (hlocal : OutTournaments r T)
    {z : V} (hz : z ∈ T) (hs : U ⊆ leftRows r T z) (hu : U.Nonempty)
    (hf : Follows r T U) : False := by
  obtain ⟨S,hsu,h⟩ := minimal_walk (fun v hv => (mem_left.mp (hs hv)).1) hu hf
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨u,hu,v,hv,ezu,euv,evx⟩ := k.sq x (h.subset hx) z hz (mem_left.mp (hs (hsu hx))).2
  have hvs := h.predecessor k hlocal hx hv evx
  have hus := h.predecessor k hlocal hvs hu euv
  have hzs := h.predecessor k hlocal hus hz ezu
  exact k.hr.loopless z (mem_left.mp (hs (hsu hzs))).2

end
end Triangle
