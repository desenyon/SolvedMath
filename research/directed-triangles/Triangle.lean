import Triangle.Counts
/-! A necessary condition for a counterexample to the directed triangle case
of Caccetta–Häggkvist. The conjecture itself is only defined here. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}
  {a b c e x y : V} {H : Finset V}

/-- The research target, stated for oriented graphs. A directed two-cycle
is already a short cycle in the more general loopless-digraph formulation. -/
def TriangleCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    (∀ v, Fintype.card V ≤ 3 * (firstNeighbors r v).card) → HasTriangle r

namespace Frame
variable (f : Frame r d a b c e H)
include f

/-- All single targets of a fixed double source have the same cycle sender. -/
theorem one_class [DecidableEq V] (hx : x ∈ H) (hy : y ∉ H)
    (hxy : r x y) (ha : r a y) :
    firstNeighbors r x ⊆ (firstNeighbors r x ∩ H) ∪ singles r H a := by
  intro z hz
  by_cases hm : z ∈ H
  · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hz,hm⟩))
  apply mem_union.mpr
  right
  refine mem_singles.mpr ⟨marked.mp ?_,hm⟩
  have h := mem_firstNeighbors.mp hz
  have h₁ := f.cross hx hy hxy
  have h₂ := f.rotate.rotate.rotate.cross hx hy hxy
  have h₃ := f.cross hx hm h
  have h₄ := f.rotate.rotate.rotate.cross hx hm h
  have h₅ := (f.cols z).1
  simp only [bit,ite_eq_right hm] at h₅
  have := marked.mpr ha
  have := bounds r b y
  have := bounds r e y
  have := bounds r c z
  have := bounds r a z
  omega

theorem large_internal [DecidableEq V] (hx : x ∈ H) (hy : y ∉ H)
    (hxy : r x y) (ha : r a y) :
    d ≤ 2 * (firstNeighbors r x ∩ H).card := by
  have hk := (card_le_card (f.one_class hx hy hxy ha)).trans (card_union_le _ _)
  have hh := f.half
  have ho := f.mindeg x
  omega

/-- The internal outdegree would always be at least half the order. -/
theorem impossible : False := by
  classical
  have hn : H.Nonempty := card_pos.mp (f.size.symm ▸ f.pos)
  obtain ⟨x,hx,hsmall⟩ := internal f.hr f.ht hn
  have hsize := f.size
  have hlarge : d ≤ 2 * (firstNeighbors r x ∩ H).card := by
    by_cases h : firstNeighbors r x ⊆ H
    · rw [inter_eq_left.mpr h]
      have := f.mindeg x
      omega
    obtain ⟨y,hy,hy'⟩ := not_subset.mp h
    have hxy := mem_firstNeighbors.mp hy
    have hc := (f.cols y).1
    simp only [bit,ite_eq_right hy'] at hc
    by_cases ha : r a y
    · exact f.large_internal hx hy' hxy ha
    by_cases hb : r b y
    · exact f.rotate.large_internal hx hy' hxy hb
    by_cases hc' : r c y
    · exact f.rotate.rotate.large_internal hx hy' hxy hc'
    rw [missed.mpr ha,missed.mpr hb,missed.mpr hc'] at hc
    exact f.rotate.rotate.rotate.large_internal hx hy' hxy (marked.mp (by omega))
  omega
end Frame

/-- In the boundary case at least five different vertices with the two
exact degrees are needed, and they collectively send edges to all vertices. -/
theorem five [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ v, d ≤ (incoming r v).card + 1) :
    Fintype.card V = 3*d ∧
    5 ≤ (univ.filter (fun v => (firstNeighbors r v).card = d ∧
      (incoming r v).card + 1 = d)).card ∧
    ∀ x, ∃ v, r v x ∧ (firstNeighbors r v).card = d ∧ (incoming r v).card + 1 = d := by
  classical
  obtain ⟨he, hp⟩ := boundary hr ht hn ho hi
  refine ⟨he,?_,hp⟩
  let T := univ.filter (Tight r)
  have htight (v : V) : Tight r v ↔ (firstNeighbors r v).card = d ∧
      (incoming r v).card + 1 = d := by
    have := partition hr v
    have h₁ := ho v
    have h₂ := hi v
    unfold Tight
    omega
  suffices 5 ≤ T.card by simpa only [T,htight] using this
  have hcov (x : V) : ∃ y ∈ T, r y x := by
    obtain ⟨y,hy,hd⟩ := hp x
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,(htight y).mpr hd⟩,hy⟩
  by_contra h
  obtain ⟨a,b,c,e,hc,hl⟩ := four_or_more hr ht hcov (by omega)
  have hall (v : V) : Tight r v ↔ v = a ∨ v = b ∨ v = c ∨ v = e := by
    simpa [T] using hl v
  obtain ⟨_, hf⟩ := make_frame hr ht he ho hi hp hc hall
  exact hf.impossible

/-- A sufficient condition with up to four exceptions to the indegree bound. -/
theorem triangle_of_four_exceptions [Nonempty V] (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ v, d ≤ (incoming r v).card + 1) (hl : (Low r d).card ≤ 4) :
    HasTriangle r := by
  classical
  by_contra ht
  obtain ⟨_, hh, _⟩ := five hr ht hn ho hi
  have hs : (univ.filter fun v => (firstNeighbors r v).card = d ∧
      (incoming r v).card + 1 = d) ⊆ Low r d := by
    intro v hv
    have := (mem_filter.mp hv).2.2
    exact mem_low.mpr (by omega)
  exact absurd (hh.trans ((card_le_card hs).trans hl)) (by decide)

end
end Triangle
