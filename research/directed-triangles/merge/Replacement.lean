import TwoParts

/-! Minimum order applies to other triangle-free orientations
on a smaller vertex set, including ones with new edges. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r s : V → V → Prop} {p : V → ℤ}
  {S A M : Finset V} {x : V}

theorem Least.modified (k : Least r) (hr : IsOriented s) (nf : ¬HasTriangle s)
    (ne : S.Nonempty) (proper : S ≠ univ) (hp : ∀ i ∈ S, 0 < p i) :
    ∃ i ∈ S, 3*weight p (portion s S i) + p i ≤ weight p S := by
  let : Nonempty S := ne.to_subtype
  suffices ∃ i ∈ S, (∑ j ∈ S, coeff s i j * p j) ≤ 0 by
    obtain ⟨i,hi,h⟩ := this
    simp only [coeff,mark,sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
      sum_sub_distrib,sum_add_distrib,sum_ite_eq,hi,ite_true,← mul_sum,← sum_filter] at h
    exact ⟨i,hi,sub_nonpos.mp h⟩
  by_contra! hn
  have hf : Feasible (inside s S) := by
    refine ⟨fun i => p i.val,fun i => hp _ i.property,?_⟩
    intro i
    have h := hn _ i.property
    rw [sum_subtype S (fun _ => Iff.rfl)] at h
    simpa only [evalRow,coeff_inside] using h
  have b := k.small S (inside s S) ⟨inside_oriented hr S,inside_free nf S,hf⟩
  rw [Fintype.card_coe] at b
  exact proper (eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ]))

/-- Replace only the arcs at x. Use A as its predecessors and M as its successors. -/
def replaceAt (r : V → V → Prop) (x : V) (A M : Finset V) (i j : V) :=
  if i = x then j ∈ M else if j = x then i ∈ A else r i j

omit [Fintype V] in
theorem replacement_oriented (hr : IsOriented r) (nm : x ∉ M) (dis : Disjoint A M) :
    IsOriented (replaceAt r x A M) := by
  apply IsOriented.of_asymmetric
  intro i j e f
  by_cases a : i = x <;> by_cases b : j = x
  · subst i;subst j;exact nm (by simpa [replaceAt] using e)
  · simp only [replaceAt,a,b,ite_true,ite_false] at e f
    exact disjoint_left.mp dis f e
  · simp only [replaceAt,a,b,ite_true,ite_false] at e f
    exact disjoint_left.mp dis e f
  simp only [replaceAt,a,b,ite_false] at e f
  exact hr.asymmetric e f

omit [Fintype V] in
theorem replacement_free (nf : ¬HasTriangle r) (hr : IsOriented (replaceAt r x A M))
    (cut : ∀ i ∈ M, ∀ j ∈ A, ¬r i j) : ¬HasTriangle (replaceAt r x A M) := by
  have atX {i j} (a : replaceAt r x A M x i) (b : replaceAt r x A M i j)
      (c : replaceAt r x A M j x) : False := by
    have ix := (different hr a).symm
    have jx := different hr c
    simp only [replaceAt,ix,jx,ite_true,ite_false] at a b c
    exact cut i a j c b
  rintro ⟨i,j,t,a,b,c⟩
  by_cases ix : i = x
  · subst i;exact atX a b c
  by_cases jx : j = x
  · subst j;exact atX b c a
  by_cases tx : t = x
  · subst t;exact atX c a b
  simp only [replaceAt,ix,jx,tx,ite_false] at a b c
  exact nf ⟨i,j,t,a,b,c⟩

end
end Triangle.Strict
