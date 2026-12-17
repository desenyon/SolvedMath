import Tiers.Saturated

/-! A triangle-free orientation in which each arc lies in a directed
four-cycle needs seven vertices to accommodate a transitive triple. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}

theorem seven_of_squares (hr : IsOriented r) (ht : ¬HasTriangle r)
    (sq : Squares r T) (tr : HasShortcut r T) : 7 ≤ T.card := by
  classical
  by_contra hsmall
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hac⟩ := tr
  obtain ⟨f,hf,g,hg,hbf,hfg,hga⟩ := sq a ha b hb hab
  obtain ⟨h,hh,e,he,hch,hhe,heb⟩ := sq b hb c hc hbc
  have af := mem_neutral.mp (Cycle.diagonal (show Cycle r a b f g from
    ⟨hab,hbf,hfg,hga⟩) hr ht)
  have ce := mem_neutral.mp (Cycle.diagonal (show Cycle r c h e b from
    ⟨hch,hhe,heb,hbc⟩) hr ht)
  have nfe : ¬ r f e := fun hfe => ht ⟨b,f,e,hbf,hfe,heb⟩
  have ef : e ≠ f := apart hr heb hbf
  have eg : e ≠ g := fun h => nfe (h.symm ▸ hfg)
  have ea : e ≠ a := fun h => ce.2.2 (h.symm ▸ hac)
  have fc : f ≠ c := fun h => af.2.1 (h.symm ▸ hac)
  have gc : g ≠ c := apart hr hga hac
  have heq : ({e,f,g,a,b,c} : Finset V) = T := by
    apply eq_of_subset_of_card_le
    · exact insert_subset he (insert_subset hf (insert_subset hg (insert_subset ha
        (insert_subset hb (singleton_subset_iff.mpr hc)))))
    simp [ef,eg,ea,different hr heb,ce.1,different hr hfg,af.1,(different hr hbf).symm,
      fc,different hr hga,apart hr hga hab,gc,different hr hab,different hr hac,different hr hbc]
    omega
  have casesT (v : V) (hv : v ∈ T) :
      v = e ∨ v = f ∨ v = g ∨ v = a ∨ v = b ∨ v = c := by
    simpa [← heq] using hv
  have hcg : r c g := by
    rcases casesT h hh with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (hr.loopless _ hhe)
    · exact False.elim (nfe hhe)
    · exact hch
    · exact False.elim (hr.asymmetric hac hch)
    · exact False.elim (hr.asymmetric hbc hch)
    · exact False.elim (hr.loopless _ hch)
  obtain ⟨m,hm,n,_,hcm,hmn,hna⟩ := sq a ha c hc hac
  have am := mem_neutral.mp (Cycle.diagonal (show Cycle r a c m n from
    ⟨hac,hcm,hmn,hna⟩) hr ht)
  have hcf : r c f := by
    rcases casesT m hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (ce.2.1 hcm)
    · exact hcm
    · exact False.elim (am.2.2 hga)
    · exact False.elim (hr.asymmetric hac hcm)
    · exact False.elim (hr.asymmetric hbc hcm)
    · exact False.elim (hr.loopless _ hcm)
  obtain ⟨u,hu,v,_,hfu,huv,hvc⟩ := sq c hc f hf hcf
  have cu := mem_neutral.mp (Cycle.diagonal (show Cycle r c f u v from
    ⟨hcf,hfu,huv,hvc⟩) hr ht)
  rcases casesT u hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact nfe hfu
  · exact hr.loopless _ hfu
  · exact cu.2.1 hcg
  · exact af.2.2 hfu
  · exact hr.asymmetric hbf hfu
  · exact hr.asymmetric hcf hfu

end
end Triangle
