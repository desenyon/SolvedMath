import ExceptionCase.Degree

/-! Growth by adding vertices with at least two successors already selected. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

def Irreducible (r : V → V → Prop) : Prop :=
  ∀ H : Finset V, H.Nonempty → ClosedOut r H → H = univ

def CanAdd (r : V → V → Prop) (S : Finset V) (v : V) : Prop :=
  v ∉ S ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ r v a ∧ r v b

/-- If the set has at least two vertices and contains every low vertex,
then as long as it is proper it admits another legal addition. -/
def Growth (r : V → V → Prop) (d : ℕ) : Prop :=
  ∀ S : Finset V, Low r d ⊆ S → 2 ≤ S.card → S ≠ univ → ∃ v, CanAdd r S v

theorem growth [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hc : Irreducible r ∨ Fintype.card V < 3*d) : Growth r d := by
  classical
  intro S hs hsize hproper
  by_contra hno
  have hne : Sᶜ.Nonempty := by
    by_contra hem
    exact hproper (eq_univ_of_forall fun x => by
      by_contra hh
      exact hem ⟨x,mem_compl.mpr hh⟩)
  have h : Region r d Sᶜ := by
    refine ⟨hne,?_,?_⟩
    · intro u hu
      exact ⟨ho u,le_of_not_gt fun h => (mem_compl.mp hu) (hs (mem_low.mpr h))⟩
    intro u hu a b ha hb hua hub
    by_contra hab
    exact hno ⟨u,mem_compl.mp hu,a,notMem_compl.mp ha,b,notMem_compl.mp hb,hab,hua,hub⟩
  obtain ⟨he,a,_,hcl,_⟩ := h.reduce hr ht (d_ge_two hr ht hn ho) hn
  rcases hc with hc | hc
  · have hall := hc _ ⟨a,mem_insert_self _ _⟩ hcl
    have hsmall : S.card ≤ 1 := by
      have hsa (v : V) (hv : v ∈ S) : v = a := by
        have hh : v ∈ insert a Sᶜ := hall.symm ▸ mem_univ _
        exact (mem_insert.mp hh).resolve_right (notMem_compl.mpr hv)
      exact card_le_one_iff.mpr fun hx hy => (hsa _ hx).trans (hsa _ hy).symm
    omega
  omega

/-- Extract a smallest nonempty successor-closed set. Outdegrees are
unchanged, while indegrees must be counted anew inside the set. -/
theorem sink [Nonempty V] (r : V → V → Prop) :
    ∃ K : Finset V, K.Nonempty ∧ ClosedOut r K ∧ Irreducible (inside r K) := by
  classical
  let C := (univ : Finset (Finset V)).filter fun K => K.Nonempty ∧ ClosedOut r K
  have h : (univ : Finset V) ∈ C :=
    mem_filter.mpr ⟨mem_univ _,univ_nonempty,fun _ _ _ _ => mem_univ _⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image C Finset.card ⟨_,h⟩
  obtain ⟨hne,hcl⟩ := (mem_filter.mp hK).2
  refine ⟨K,hne,hcl,?_⟩
  intro Y hY hc
  let f : K ↪ V := Function.Embedding.subtype (fun v => v ∈ K)
  have hc' : ClosedOut r (Y.map f) := by
    intro u v hu huv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    let b : K := ⟨v,hcl a.property huv⟩
    exact mem_map.mpr ⟨b,hc ha huv,rfl⟩
  have hs := hmin (Y.map f) (mem_filter.mpr ⟨mem_univ _,hY.map,hc'⟩)
  rw [card_map,← Fintype.card_coe] at hs
  exact eq_univ_of_card _ (le_antisymm (card_le_univ _) hs)

theorem sink_out [DecidableEq V] {K : Finset V} (hc : ClosedOut r K) (u : K) :
    (firstNeighbors (inside r K) u).card = (firstNeighbors r u).card := by
  have hs : firstNeighbors r u ⊆ K := fun _ h => hc u.property (mem_firstNeighbors.mp h)
  rw [inside_out,inter_eq_left.mpr hs]

end
end Triangle
