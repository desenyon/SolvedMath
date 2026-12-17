import Pruning

/-! Apply order minimality after retaining two disjoint sets, using
independent weights on each. No structural hypothesis on the cut. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {p w : V → ℤ}
  {S D : Finset V}

def portion (r : V → V → Prop) (S : Finset V) (i : V) := S.filter (r i)

omit [Fintype V] in
@[simp] theorem mem_portion {i j : V} : j ∈ portion r S i ↔ j ∈ S ∧ r i j := mem_filter

omit [Fintype V] in
theorem split_mass (dis : Disjoint S D) (p w : V → ℤ) :
    weight (fun i => if i ∈ S then p i else w i) (S ∪ D) = weight p S + weight w D := by
  unfold weight
  rw [sum_union dis]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_left hi
  exact sum_congr rfl fun i hi => ite_eq_right (fun h => disjoint_left.mp dis h hi)

omit [Fintype V] in
theorem split_neighbors (dis : Disjoint S D) (p w : V → ℤ) (r : V → V → Prop) (i : V) :
    weight (fun j => if j ∈ S then p j else w j) (portion r (S ∪ D) i) =
      weight p (portion r S i) + weight w (portion r D i) := by
  have eq : portion r (S ∪ D) i = portion r S i ∪ portion r D i := filter_union _ _ _
  have sub : portion r S i ⊆ S := filter_subset _ _
  have sub' : portion r D i ⊆ D := filter_subset _ _
  unfold weight
  rw [eq,sum_union (dis.mono sub sub')]
  congr 1
  · exact sum_congr rfl fun j hj => ite_eq_left (sub hj)
  exact sum_congr rfl fun j hj => ite_eq_right (fun h => disjoint_left.mp dis h (sub' hj))

theorem Least.two_parts (k : Least r)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (dis : Disjoint S D) (ne : (S ∪ D).Nonempty) (proper : S ∪ D ≠ univ) :
    (∃ i ∈ S, 3*(weight p (portion r S i) + weight w (portion r D i)) + p i ≤
      weight p S + weight w D) ∨
    (∃ i ∈ D, 3*(weight p (portion r S i) + weight w (portion r D i)) + w i ≤
      weight p S + weight w D) := by
  let f (i : V) := if i ∈ S then p i else w i
  have hf (i : V) : 0 ≤ f i := by unfold f;split <;> [exact hp i;exact hw i]
  obtain ⟨i,hi,h⟩ := k.weak_proper ne proper hf
  simp only [coeff,mark,sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,hi,ite_true,← mul_sum,← sum_filter] at h
  change 3*weight f (portion r (S ∪ D) i) + f i - weight f (S ∪ D) ≤ 0 at h
  rw [sub_nonpos,split_neighbors dis p w,split_mass dis p w] at h
  rcases mem_union.mp hi with m|m
  · exact .inl ⟨i,m,by simpa only [f,ite_eq_left m] using h⟩
  have n : i ∉ S := fun e => disjoint_left.mp dis e m
  exact .inr ⟨i,m,by simpa only [f,ite_eq_right n] using h⟩

end
end Triangle.Strict
