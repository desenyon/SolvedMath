import Missing

/-! An inclusion-maximal family of disjoint directed triangles covers
a triangle transversal. Counting the covered vertices turns the
transversal bound into a bound on every such packing. -/
open Finset Triangle OAI.SeymourSecondNeighborhood
namespace Packing
noncomputable section
variable {V : Type*} [DecidableEq V] {r : V → V → Prop}
  {T : Finset V} {P : Finset (Finset V)} {d : ℕ}

/-- A triangle is represented by its set of vertices, independent of
the choice of its starting vertex. -/
def IsTriangle (r : V → V → Prop) (T : Finset V) : Prop :=
  ∃ a b c, T = {a,b,c} ∧ r a b ∧ r b c ∧ r c a

def IsPacking (r : V → V → Prop) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, IsTriangle r T) ∧ (P : Set (Finset V)).PairwiseDisjoint id

/-- Maximal for inclusion among triangle packings in the given graph. -/
abbrev IsMaximalPacking (r : V → V → Prop) (P : Finset (Finset V)) : Prop :=
  Maximal (IsPacking r) P

def covered (P : Finset (Finset V)) : Finset V := P.biUnion id

theorem IsTriangle.card (t : IsTriangle r T) (hr : IsOriented r) :
    T.card = 3 := by
  obtain ⟨a,b,c,eq,ab,bc,ca⟩ := t
  exact card_eq_three.mpr ⟨a,b,c,fun e => hr.loopless b (e ▸ ab),
    fun e => hr.loopless c (e ▸ ca),fun e => hr.loopless c (e ▸ bc),eq⟩

theorem IsPacking.card_covered (p : IsPacking r P) (hr : IsOriented r) :
    (covered P).card = 3*P.card := by
  rw [covered,card_biUnion p.2]
  calc
    _ = ∑ _ ∈ P, 3 := sum_congr rfl fun T h => (p.1 T h).card hr
    _ = _ := by simp [Nat.mul_comm]

variable [Fintype V]

theorem IsMaximalPacking.free (p : IsMaximalPacking r P) :
    Free r (univ \ covered P) := by
  intro a ha b hb c hc ab bc ca
  let T : Finset V := {a,b,c}
  have uncovered (x) (hx : x ∈ T) : x ∉ covered P := by
    simp only [T,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (mem_sdiff.mp ha).2
    · exact (mem_sdiff.mp hb).2
    · exact (mem_sdiff.mp hc).2
  have add : IsPacking r (insert T P) := by
    constructor
    · intro S h
      rcases mem_insert.mp h with rfl|h
      · exact ⟨a,b,c,rfl,ab,bc,ca⟩
      exact p.1.1 S h
    rw [coe_insert]
    refine p.1.2.insert ?_
    intro S h _
    exact disjoint_left.mpr fun x hx hy =>
      uncovered x hx (mem_biUnion.mpr ⟨S,h,hy⟩)
  have old : insert T P ⊆ P := p.2 add (subset_insert T P)
  have member : T ∈ P := old (mem_insert_self _ _)
  exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨T,member,mem_insert_self _ _⟩)

theorem exists_maximal_packing (r : V → V → Prop) :
    ∃ P, IsMaximalPacking r P := by
  classical
  let F := univ.filter (IsPacking r)
  have empty : IsPacking r ∅ := by simp [IsPacking]
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨P,hp,hm⟩ := Finset.exists_maximal ne
  exact ⟨P,(mem_filter.mp hp).2,fun _ h sub => hm (mem_filter.mpr ⟨mem_univ _,h⟩) sub⟩

variable [Nonempty V]

theorem maximal_packing_bound (hr : IsOriented r)
    (deg : ∀ v, d ≤ (firstNeighbors r v).card) (p : IsMaximalPacking r P) :
    (d-3*P.card)*(d-3*P.card+1) + 2*Fintype.card V*d + Fintype.card V ≤
      Fintype.card V * Fintype.card V := by
  have h := removal hr deg (covered P) p.free
  rw [IsPacking.card_covered p.1 hr] at h
  exact h

end
end Packing
