import Absorption
import Budget

/-!
If the deleted group has a common predecessor, the replacement in
Least.absorb cannot omit any surviving predecessor of that group.
-/

open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q : V → ℤ} {a c : ℤ} {B A : Finset V}

theorem Least.absorb_touch (k : Least r) (l : Levels r p q a)
    (hc : 0 < c) {x : V} (hx : x ∉ B) (common : ∀ j ∈ B, r x j)
    (pay : ∀ i ∈ univ \ B, 3*weight p (portion r B i) + c <
      weight p B + a + 3*(if i ∈ A then c else 0)) :
    2*weight p B < 2*c + a ∧
    ∀ i ∈ univ \ B, ∀ j ∈ B, r i j → i ∈ A := by
  have eq : portion r B x = B := filter_true_of_mem common
  have bound := pay x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  rw [eq] at bound
  have price : 2*weight p B < 2*c + a := by split at bound <;> omega
  refine ⟨price, ?_⟩
  intro i hi j hj e
  by_contra bad
  have row := pay i hi
  rw [ite_eq_right bad] at row
  have pmin := k.reflects.half k.oriented l j
  have sub : ({j} : Finset V) ⊆ portion r B i :=
    singleton_subset_iff.mpr (mem_portion.mpr ⟨hj,e⟩)
  have le := weight_mono (fun v => (l.left v).le) sub
  simp only [weight, sum_singleton] at le
  unfold weight at *
  omega

end
end Triangle.Strict
#print axioms Triangle.Strict.Least.absorb_touch
