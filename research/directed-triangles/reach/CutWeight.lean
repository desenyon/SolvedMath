import Separator

/-! A lower bound on the total weight of the separating vertices
in terms of the number of surviving vertices and the level gain. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}
  {B S T : Finset V}

theorem Levels.cut_weight (l : Levels r p q a) (k : Packed r)
    (ns : S.Nonempty) (nt : T.Nonempty) (ds : Disjoint S B) (dt : Disjoint T B)
    (st : Disjoint S T) (cover : ∀ i, i ∈ S ∨ i ∈ T ∨ i ∈ B)
    (cut : ∀ i ∈ S, ∀ j ∈ T, ¬r i j) :
    weight (fun i => min (p i) (q i)) (univ \ B) + 2*a ≤ 2*(weight p B+weight q B) ∧
    (((univ \ B).card : ℤ) + 4)*a ≤ 4*(weight p B + weight q B) := by
  let m := fun i => min (p i) (q i)
  have e : weight m univ + dist p q = ∑ i, p i := by
    rw [l.same]
    unfold weight dist
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold m rise;omega
  have z := l.separator k ns nt ds dt st cover cut
  have t := weight_diff m (subset_univ B)
  change _ ≤ dist p q + (2*(weight p B + weight q B) + weight m B) at z
  have b : weight m (univ \ B) + 2*a ≤ 2*(weight p B+weight q B) := by omega
  refine ⟨b,?_⟩
  have h (i : V) : a ≤ 2*m i := by
    have := k.reflects.half k.oriented l i
    have := k.reverse.reflects.half k.reverse.oriented l.reverse i
    unfold m
    omega
  have g := sum_le_sum (s := univ \ B) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at g
  unfold weight at b
  rw [add_mul]
  unfold weight
  omega

end
end Triangle.Strict
