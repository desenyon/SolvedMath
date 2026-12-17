import Sides

/-! A family of vertices in U covering all cross targets by closed
in-neighborhoods must pay a minimum cost in missed L-mass. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {S T : Finset V}

omit [Fintype V] in
theorem weight_union [DecidableEq V] (hp : ∀ i, 0 ≤ p i) (S T : Finset V) :
    weight p (S ∪ T) ≤ weight p S + weight p T := by
  have eq : weight p (S ∪ T) + weight p (S ∩ T) = weight p S + weight p T :=
    sum_union_inter
  have h : 0 ≤ weight p (S ∩ T) := sum_nonneg fun i _ => hp i
  omega

open scoped Classical in
def absent (r : V → V → Prop) (x v : V) := incoming r x \ firstNeighbors r v

@[simp] theorem mem_absent {i v : V} : i ∈ absent r x v ↔ r i x ∧ ¬r v i :=
  by simp [absent]

open scoped Classical in
def uncovered (r : V → V → Prop) (x : V) (S : Finset V) :=
  S.biUnion (absent r x)

@[simp] theorem mem_uncovered {i : V} :
    i ∈ uncovered r x S ↔ ∃ v ∈ S, r i x ∧ ¬r v i := by simp [uncovered]

theorem uncovered_le (hp : ∀ i, 0 ≤ p i) (r : V → V → Prop) (x : V) (S : Finset V) :
    weight p (uncovered r x S) ≤ ∑ v ∈ S, weight p (absent r x v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight,uncovered]
  | @insert v S hv ih =>
    have e : uncovered r x (insert v S) = absent r x v ∪ uncovered r x S := by
      ext i
      simp [or_and_right,exists_or]
    rw [sum_insert hv,e]
    exact (weight_union hp _ _).trans (add_le_add_right ih _)

def Guards (r : V → V → Prop) (x y : V) (S : Finset V) : Prop :=
  ∀ i, r i x → ∀ u, r y u → r i u → ∃ v ∈ S, u = v ∨ r u v

theorem Single.guard_cost (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (hc : Guards r x y S) :
    excessL r p a x ≤ 2*∑ v ∈ S, weight p (absent r x v) := by
  have sub : uncovered r x S ⊆ incoming r x := by
    intro i hi
    obtain ⟨_,_,ix,_⟩ := mem_uncovered.mp hi
    exact mem_incoming.mpr ix
  have cover (i) (ix : r i x) (u) (yu : r y u) (iu : r i u) : i ∈ uncovered r x S := by
    obtain ⟨v,hv,e⟩ := hc i ix u yu iu
    refine mem_uncovered.mpr ⟨v,hv,ix,?_⟩
    rcases e with rfl|uv
    · exact k.oriented.asymmetric iu
    exact fun vi => k.free ⟨i,u,v,iu,uv,vi⟩
  have le := uncovered_le (fun i => (l.left i).le) r x S
  have := h.hit k l _ sub cover
  omega

end
end Triangle.Strict
