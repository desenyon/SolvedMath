import Descent.Remaining

/-! Reduction of the original one-third outdegree problem.
The equivalence does not establish either side. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop} {d : ℕ}

structure Frontier (r : V → V → Prop) (d : ℕ) : Prop where
  oriented : IsOriented r
  degree : 2 ≤ d
  order : Fintype.card V ≤ 3*d
  close : 3*d ≤ Fintype.card V + 1
  regular : ∀ v, (firstNeighbors r v).card = d
  minimal : ¬Smaller r
  connected : Irreducible r
  common : Fintype.card V < 3*d → ∀ x y, x ≠ y → ∃ u, r u x ∧ r u y
  cases : Alternatives r d

def FrontierCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop) (d : ℕ),
    Frontier r d → HasTriangle r

omit [Nonempty V] in
theorem trim_for_frontier (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ u, d ≤ (firstNeighbors r u).card) :
    ∃ s : V → V → Prop, IsOriented s ∧ ¬HasTriangle s ∧
      ∀ u, (firstNeighbors s u).card = d := by
  classical
  choose f hf he using fun u => exists_subset_card_eq (ho u)
  let s : V → V → Prop := fun u v => v ∈ f u
  have hsub {u v : V} (h : s u v) : r u v := mem_firstNeighbors.mp (hf u h)
  refine ⟨s,IsOriented.of_asymmetric (fun h h' => hr.asymmetric (hsub h) (hsub h')),?_,?_⟩
  · rintro ⟨a,b,c,h₁,h₂,h₃⟩
    exact ht ⟨a,b,c,hsub h₁,hsub h₂,hsub h₃⟩
  intro u
  have h : firstNeighbors s u = f u := by ext; simp [s]
  rw [h,he]

omit [Nonempty V] in
theorem smaller_bound (hr : IsOriented r) (ht : ¬HasTriangle r) (h : Smaller r) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop),
      Fintype.card W < Fintype.card V ∧ IsOriented s ∧ ¬HasTriangle s ∧
        ∀ w, Fintype.card W ≤ 3*(firstNeighbors s w).card := by
  classical
  obtain ⟨X,hx,hn,hout⟩ := h
  obtain ⟨v,hv⟩ := hx
  have lt := card_lt_card (show X ⊂ univ from
    ⟨subset_univ X,fun h => hn (Subset.antisymm (subset_univ _) h)⟩)
  rw [card_univ] at lt
  refine ⟨X,inferInstance,⟨⟨v,hv⟩⟩,inside r X,?_,inside_oriented hr X,
    inside_free ht X,?_⟩
  · simpa using lt
  intro u
  have eq : firstNeighbors r u.val ∩ X = rightRows r X u.val := by
    ext
    simp [and_comm]
  rw [inside_out,eq,Fintype.card_coe]
  exact hout _ u.property

theorem frontier_suffices (h : FrontierCase) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), Fintype.card V = n →
      IsOriented r → (∀ v, Fintype.card V ≤ 3*(firstNeighbors r v).card) → HasTriangle r := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ r hn hr ho
    by_contra ht
    obtain ⟨x,_,hx⟩ := exists_min_image univ (fun v => (firstNeighbors r v).card) univ_nonempty
    let d := (firstNeighbors r x).card
    have hs : Fintype.card V ≤ 3*d := ho x
    obtain ⟨s,hsr,hst,reg⟩ := trim_for_frontier (d := d) hr ht (fun u => hx u (mem_univ _))
    have os (v) : d ≤ (firstNeighbors s v).card := (reg v).ge
    by_cases sm : Smaller s
    · obtain ⟨W,fw,nw,t,lt,tr,tt,td⟩ := smaller_bound hsr hst sm
      exact tt (ih _ (lt.trans_eq hn) W t rfl tr td)
    have k : Obstruction s d := ⟨hsr,hst,hs,os,sm⟩
    exact hst (h V s d ⟨hsr,d_ge_two hsr hst hs os,hs,k.close,reg,sm,k.connected,
      fun hl _ _ ne => k.predecessor hl ne,k.alternatives⟩)

theorem triangle_iff_frontier : TriangleCase ↔ FrontierCase := by
  constructor
  · intro h V _ _ r d k
    exact h V r k.oriented (fun v => by rw [k.regular v];exact k.order)
  intro h V _ _ r hr ho
  exact frontier_suffices h _ V r rfl hr ho

end
end Triangle
