import Replacement

/-! A test for adding a single new vertex to an induced subgraph.
The enlarged test graph must still be smaller than the original. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {p : V → ℤ}
  {S A M : Finset V} {x : V} {c : ℤ}

theorem Least.one_vertex (k : Least r) (hp : ∀ i, 0 < p i) (hc : 0 < c)
    (nx : x ∉ S) (proper : insert x S ≠ univ)
    (m : M ⊆ S) (dis : Disjoint A M) (cut : ∀ i ∈ M, ∀ j ∈ A, ¬r i j) :
    3*weight p M ≤ weight p S ∨
    ∃ i ∈ S, 3*(weight p (portion r S i) + (if i ∈ A then c else 0)) + p i ≤
      weight p S + c := by
  let s := replaceAt r x A M
  let w (i : V) := if i = x then c else p i
  have neq {i : V} (hi : i ∈ S) : i ≠ x := fun e => nx (e ▸ hi)
  have hw (i) : 0 < w i := by unfold w;split <;> [exact hc;exact hp i]
  have hr : IsOriented s := replacement_oriented k.oriented (fun e => nx (m e)) dis
  have hf : ¬HasTriangle s := replacement_free k.free hr cut
  have ws : weight w S = weight p S :=
    sum_congr rfl fun i hi => ite_eq_right (neq hi)
  have total : weight w (insert x S) = c + weight p S := by
    rw [← ws]
    unfold weight
    rw [sum_insert nx,show w x = c from ite_eq_left rfl]
  obtain ⟨i,hi,b⟩ := k.modified hr hf (insert_nonempty x S) proper (fun j _ => hw j)
  rw [total] at b
  rcases mem_insert.mp hi with e|e
  · subst i
    left
    have sub : M ⊆ insert x S := m.trans (subset_insert _ _)
    have portion_eq : portion s (insert x S) x = M := by
      ext j
      simp only [mem_portion,s,replaceAt,ite_true]
      exact and_iff_right_of_imp (fun h => sub h)
    have wm : weight w M = weight p M := sum_congr rfl fun j hj => ite_eq_right (neq (m hj))
    rw [portion_eq,wm,show w x = c from ite_eq_left rfl] at b
    omega
  refine .inr ⟨i,e,?_⟩
  have ix := neq e
  have portion_eq : weight w (portion s (insert x S) i) =
      (if i ∈ A then c else 0) + weight p (portion r S i) := by
    unfold portion weight
    rw [sum_filter,sum_insert nx,sum_filter]
    congr 1
    · simp [s,replaceAt,ix,w]
    apply sum_congr rfl
    intro j hj
    simp only [s,replaceAt,ix,neq hj,w,ite_false]
  rw [portion_eq,show w i = p i from ite_eq_right ix] at b
  omega

end
end Triangle.Strict
