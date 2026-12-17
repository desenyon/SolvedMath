import Tiers.Paths

/-! Trace four predecessors from a maximum weight. Equality on two
consecutive two-step paths forces a return to the start, and excludes
all edges from the cycle to another support vertex. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.NoShortcuts
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S : Finset V} {q : V → ℤ}
variable (h : NoShortcuts r S q)
include h

theorem cycle [DecidableEq V] : ∃ a b c e, Cycle r a b c e ∧ S = {a,b,c,e} := by
  obtain ⟨f,hf,hm⟩ := exists_max_image S q h.charges.balanced.nonempty
  obtain ⟨e,he,hef⟩ := h.cover f
  obtain ⟨c,hc,hce⟩ := h.cover e
  obtain ⟨b,hb,hbc⟩ := h.cover c
  obtain ⟨a,ha,hab⟩ := h.cover b
  obtain ⟨hcf,h₁⟩ := h.path hc he hf hce hef (hm c hc)
  obtain ⟨_,h₂⟩ := h.path ha hb hc hab hbc ((hm a ha).trans hcf.ge)
  have hae : a ≠ e := by rintro rfl;exact h.ht ⟨a,b,c,hab,hbc,hce⟩
  have haf : a = f := by
    by_contra hne
    have har := (h₁ a ha (apart h.hr hab hbc) hae hne).1
    have her := (h₂ e he hae.symm (apart h.hr hbc hce).symm (different h.hr hce).symm).1
    have ha' := har.resolve_left (h.sparse a ha b hb c hc hab hbc)
    have he' := her.resolve_right (fun h' => h.ht ⟨b,c,e,hbc,hce,h'⟩)
    exact h.hr.asymmetric ha' he'
  subst f
  let K : Finset V := {a,b,c,e}
  have hs : K ⊆ S := insert_subset ha (insert_subset hb
    (insert_subset hc (singleton_subset_iff.mpr he)))
  have hno (u : V) (hu : u ∈ S \ K) (v : V) (hv : v ∈ K) : ¬r v u := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    simp only [K,mem_insert,mem_singleton,not_or] at hn
    obtain ⟨hua,hub,huc,hue⟩ := hn
    obtain ⟨_,hcu,heu⟩ := h₁ u hu huc hue hua
    obtain ⟨_,hau,hbu⟩ := h₂ u hu hua hub huc
    simp only [K,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  have hp (u : V) (hu : u ∈ S \ K) : ∃ v ∈ S \ K, r v u := by
    obtain ⟨v,hv,hvu⟩ := h.cover u
    exact ⟨v,mem_sdiff.mpr ⟨hv,fun k => hno u hu v k hvu⟩,hvu⟩
  refine ⟨a,b,c,e,⟨hab,hbc,hce,hef⟩,Subset.antisymm ?_ hs⟩
  by_contra hn
  obtain ⟨u,hu,hm⟩ := exists_max_image (S \ K) q (sdiff_nonempty.mpr hn)
  obtain ⟨v,hv,hvu⟩ := hp u hu
  obtain ⟨w,hw,hwv⟩ := hp v hv
  have ne (j : V) (hj : j ∈ S \ K) : a ≠ j := by
    rintro rfl
    exact (mem_sdiff.mp hj).2 (by simp [K])
  have h' := (h.path (mem_sdiff.mp hw).1 (mem_sdiff.mp hv).1 (mem_sdiff.mp hu).1
    hwv hvu (hm w hw)).2 a ha (ne w hw) (ne v hv) (ne u hu)
  exact h'.1.elim (hno w hw a (by simp [K])) (hno v hv a (by simp [K]))

end
end Triangle.NoShortcuts
