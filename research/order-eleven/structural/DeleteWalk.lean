import WalkTest

/-! An equality on the vertex-deleted graph gives a one-row
response. The first two walk tests constrain order and arc count. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V} {w : V → ℤ}

def remainingArcs (r : V → V → Prop) (x : V) : ℤ :=
  ∑ i ∈ univ.erase x, (((firstNeighbors r i).erase x).card:ℤ)

theorem walk_one (r : V → V → Prop) (x : V) :
    walkTest r x 1 = (Fintype.card V:ℤ) - 1 := by
  have : Nonempty V := ⟨x⟩
  have h : 1 ≤ Fintype.card V := Fintype.card_pos
  simp [walkTest,traceStep,card_erase_of_mem (mem_univ x),Int.natCast_sub h]

theorem walk_two (r : V → V → Prop) (x : V) :
    walkTest r x 2 = (Fintype.card V:ℤ) - 1 - 3 * remainingArcs r x := by
  have : Nonempty V := ⟨x⟩
  have h : 1 ≤ Fintype.card V := Fintype.card_pos
  simp [walkTest,traceStep,sum_sub_distrib,card_erase_of_mem (mem_univ x),
    Int.natCast_sub h,remainingArcs,mul_sub,mul_sum]

theorem Least.deletion_response (k : Least r) (wx : w x = 0)
    (wp : ∀ i, i ≠ x → 0 < w i) (non : ∀ i, i ≠ x → 0 ≤ evalRow r w i) :
    Response r x w := by
  have eq := k.erase_rigid wx wp non
  have nn (i) : 0 ≤ w i := by
    by_cases e : i = x
    · rw [e,wx]
    exact (wp i e).le
  refine ⟨nn,?_,eq⟩
  by_contra! bad
  have u (i) : 0 ≤ evalRow r (fun j => -w j) i := by
    rw [neg_eval,neg_nonneg]
    by_cases e : i = x
    · rwa [e]
    exact (eq i e).le
  obtain ⟨y,hy⟩ := card_pos.mp (k.good.out x)
  have ne : y ≠ x := fun e => k.oriented.loopless x (by
    have a := mem_firstNeighbors.mp hy
    rwa [e] at a)
  exact (wp y ne).not_ge (neg_nonneg.mp (k.reflects _ u y))

theorem Least.deletion_congruences (k : Least r) (wx : w x = 0)
    (wp : ∀ i, i ≠ x → 0 < w i) (non : ∀ i, i ≠ x → 0 ≤ evalRow r w i) :
    Fintype.card V % 3 = 2 ∧ (9:ℤ) ∣ (Fintype.card V:ℤ) - 2 - 3 * remainingArcs r x := by
  have z := k.deletion_response wx wp non
  have a := z.walk wx 1
  have b := z.walk wx 2
  rw [walk_one,pow_one] at a
  rw [walk_two,show (3:ℤ)^2 = 9 from rfl] at b
  constructor <;> omega

theorem Least.deleted_strict (k : Least r) (wx : w x = 0)
    (wp : ∀ i, i ≠ x → 0 < w i) (n : Fintype.card V % 3 ≠ 2) :
    ∃ i, i ≠ x ∧ 3 * (∑ j ∈ firstNeighbors r i, w j) + w i < ∑ j, w j := by
  by_contra! bad
  exact n (k.deletion_congruences wx wp
    (fun i h => by rw [formula];exact sub_nonneg.mpr (bad i h))).1

end
end Triangle.Strict
