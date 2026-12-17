import Descent.Weights

/-! Relative positive dependence on a nonempty set of new rows.
Only tests vanishing on the old support are used. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T U Z : Finset V}

def Pass (r : V → V → Prop) (Z S : Finset V) : Prop :=
  ∀ w, Vanishes r Z w → ∃ x ∈ S, score r x w ≤ 0

theorem relative_dependence (h : Balanced r T) (hn : ¬T ⊆ Z) :
    ∃ S ⊆ T, S.Nonempty ∧ Disjoint Z S ∧ ∃ q : V → ℤ,
      (∀ x ∈ S, 0 < q x) ∧ ∀ w, Vanishes r Z w → ∑ x ∈ S, q x * score r x w = 0 := by
  classical
  have ht : Pass r Z (T \ Z) := by
    intro w hw
    by_contra hh
    have hp (x) (hx : x ∈ T \ Z) : 0 < score r x w := lt_of_not_ge fun k => hh ⟨x,hx,k⟩
    have ha (x) (hx : x ∈ T) : 0 ≤ score r x w := by
      by_cases he : x ∈ Z
      · exact (hw x he).ge
      exact (hp x (mem_sdiff.mpr ⟨hx,he⟩)).le
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
    exact (hp x (mem_sdiff.mpr ⟨hx,hx'⟩)).ne' (h.equal w ha x hx)
  let C := (T \ Z).powerset.filter (Pass r Z)
  obtain ⟨S,hS,hmin⟩ := exists_min_image C Finset.card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  obtain ⟨hst,htest⟩ := mem_filter.mp hS
  have hu := mem_powerset.mp hst
  obtain ⟨v,hv,_⟩ := htest (fun _ => 0) (by intro x _;simp [score])
  have he : S.Nonempty := ⟨v,hv⟩
  have sep (x) (hx : x ∈ S) : ∃ b, Vanishes r Z b ∧
      ∀ u ∈ S, u ≠ x → 0 < score r u b := by
    by_contra hn
    have hpass : Pass r Z (S.erase x) := by
      intro b hb
      by_contra hf
      exact hn ⟨b,hb,fun u hu ne => lt_of_not_ge fun hle =>
        hf ⟨u,mem_erase.mpr ⟨ne,hu⟩,hle⟩⟩
    have := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x S).trans hu),hpass⟩)
    have := card_erase_add_one hx
    omega
  refine ⟨S,fun _ hx => (mem_sdiff.mp (hu hx)).1,he,disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp (hu hy)).2 hx),dependence S he Z ?_ sep⟩
  intro w hz hw x hx
  obtain ⟨b,hb,hb'⟩ := sep x hx
  let m := max 0 (1 - score r x b)
  have hm : 0 ≤ m := le_max_left _ _
  obtain ⟨u,hmem,ht'⟩ := htest (b + fun v => m * w v) (by
    intro i hi
    rw [score_add,score_scale,hb i hi,hz i hi,mul_zero,add_zero])
  rw [score_add,score_scale] at ht'
  by_cases heq : u = x
  · subst u
    by_contra hneq
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score r x w by
      have := hw x hx
      omega) hm
    unfold m at *
    omega
  have := hb' u hmem heq
  have := Int.mul_nonneg hm (hw u hmem)
  omega

end
end Triangle
