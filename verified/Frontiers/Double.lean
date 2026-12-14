import Frontiers.Growth
/-! Cartesian product with one edge. Edges of the matching are labeled
by vertices of the old graph. -/
noncomputable section
namespace Cube
open Stars Finset
variable {V E C : Type} (G : Host V E)
def double : Host (V ⊕ V) (V ⊕ (E ⊕ E)) where
  a := Sum.elim Sum.inl (G.join G).a
  b := Sum.elim Sum.inr (G.join G).b
  loopless e := by
    cases e with
    | inl i => simp
    | inr e => exact (G.join G).loopless e
  simple e f h := by
    have l := fun i : V => Set.ext_iff.mp h (Sum.inl i)
    have r := fun i : V => Set.ext_iff.mp h (Sum.inr i)
    cases e with
    | inl i =>
      cases f with
      | inl j => simpa using l i
      | inr f =>
        cases f
        · simpa [Host.join] using r i
        · simpa [Host.join] using l i
    | inr e =>
      cases f with
      | inl j =>
        cases e
        · simpa [Host.join] using r j
        · simpa [Host.join] using l j
      | inr f => exact congrArg Sum.inr ((G.join G).simple e f h)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq C]
def bump (c : C) (a : C → ℕ) : C → ℕ := fun b => (if c=b then 1 else 0) + a b
def counts (x : E → C) (i : V) (c : C) :=
  ∑ e : E, if (i = G.a e ∨ i = G.b e) ∧ x e = c then 1 else (0:ℕ)

omit [DecidableEq E] [Fintype V] in
lemma counts_card (x : E → C) (i : V) (c : C) :
    counts G x i c = ((G.inc univ i).filter fun e => x e = c).card := by
  simp [counts,Host.inc,filter_filter]

omit [DecidableEq E] in
lemma left (x : V ⊕ (E ⊕ E) → C) (i : V) :
    counts (double G) x (.inl i) =
    bump (x (.inl i)) (counts G (fun e => x (.inr (.inl e))) i) := by
  funext c
  simp only [counts,Fintype.sum_sum_type,double,Host.join,Sum.elim_inl,Sum.elim_inr,
    Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inl_ne_inr,or_false,false_or,false_and,
    if_false,sum_const_zero,add_zero,bump]
  simp_rw [ite_and,Fintype.sum_ite_eq]

omit [DecidableEq E] in
lemma right (x : V ⊕ (E ⊕ E) → C) (i : V) :
    counts (double G) x (.inr i) =
    bump (x (.inl i)) (counts G (fun e => x (.inr (.inr e))) i) := by
  funext c
  simp only [counts,Fintype.sum_sum_type,double,Host.join,Sum.elim_inl,Sum.elim_inr,
    Sum.map_inl,Sum.map_inr,Sum.inr.injEq,Sum.inr_ne_inl,or_false,false_or,false_and,
    if_false,sum_const_zero,zero_add,bump]
  simp_rw [ite_and,Fintype.sum_ite_eq]
end Cube
