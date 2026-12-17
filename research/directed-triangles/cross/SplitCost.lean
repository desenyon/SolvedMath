import SplitCycle

/-! Sum two incidence estimates over L. A source to the four-cycle
is missed at least twice there. A source to t is missed by v and z. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y t u v w z : V}

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2500000 in
theorem split_cost : ∀ T A B C D E F G H : Bool,
    (T → F ∧ H) → (A → E ∧ G) → (B → F ∧ H) → (C → G ∧ F) → (D → H ∧ E) →
    let d := A || (B || (C || D))
    let bill := fee (T || d) (E || (F || (G || H))) d
    let m := bit E + bit F + bit G + bit H
    3*bill + 10*bit d ≤ 15*m ∧ 6*bill + 24*bit d ≤ 24*m + 12*bit H := by
  dsimp only
  decide +kernel

open scoped Classical

theorem SplitCycle.row (g : SplitCycle r y t u v w z) (k : Packed r)
    {i : V} (ix : r i x) :
    let m := bit (flag (i ∈ absent r x u)) + bit (flag (i ∈ absent r x v)) +
      bit (flag (i ∈ absent r x w)) + bit (flag (i ∈ absent r x z))
    let d := bit (flag (i ∈ crossInto r x {u,v,w,z}))
    3*pays r x y {u,v,w,z} i + 10*d ≤ 15*m ∧
    6*pays r x y {u,v,w,z} i + 24*d ≤ 24*m + 12*bit (flag (i ∈ absent r x z)) := by
  have b := split_cost (flag (r i t)) (flag (r i u)) (flag (r i v))
    (flag (r i w)) (flag (r i z)) (flag (¬r u i)) (flag (¬r v i))
    (flag (¬r w i)) (flag (¬r z i))
  simp only [flag_iff] at b
  have bad {j l : V} (ij : r i j) (jl : r j l) : ¬r l i := fun li => k.free ⟨i,j,l,ij,jl,li⟩
  have e := b (fun it => ⟨bad it g.tv,bad it g.tz⟩)
    (fun iu => ⟨k.oriented.asymmetric iu,bad iu g.uw⟩)
    (fun iv => ⟨k.oriented.asymmetric iv,bad iv g.vz⟩)
    (fun iw => ⟨k.oriented.asymmetric iw,bad iw g.wv⟩)
    (fun iz => ⟨k.oriented.asymmetric iz,bad iz g.zu⟩)
  simp only [pays_eq,g.cover,crossInto,mem_filter,mem_incoming,ix,true_and,
    mem_uncovered,mem_absent,exists_mem_insert,mem_singleton,exists_eq_left,flag_or]
  exact e

theorem SplitCycle.total (g : SplitCycle r y t u v w z) (k : Packed r)
    {p : V → ℤ} (hp : ∀ i, 0 ≤ p i) (x : V) :
    let m := weight p (absent r x u) + weight p (absent r x v) +
      weight p (absent r x w) + weight p (absent r x z)
    let d := weight p (crossInto r x {u,v,w,z})
    3*charge r p x y {u,v,w,z} + 10*d ≤ 15*m ∧
    6*charge r p x y {u,v,w,z} + 24*d ≤ 24*m + 12*weight p (absent r x z) := by
  have cross (D) : crossInto r x D ⊆ incoming r x := filter_subset _ _
  have miss (i) : absent r x i ⊆ incoming r x := sdiff_subset
  rw [weighted_bits p (cross _),pays_sum,weighted_bits p (miss _),
    weighted_bits p (miss _),weighted_bits p (miss _),weighted_bits p (miss _)]
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i hi
    have m := mul_le_mul_of_nonneg_right (g.row k (mem_incoming.mp hi)).1 (hp i)
    simpa only [add_mul,mul_assoc] using m
  apply sum_le_sum
  intro i hi
  have m := mul_le_mul_of_nonneg_right (g.row k (mem_incoming.mp hi)).2 (hp i)
  simpa only [add_mul,mul_assoc] using m

end
end Triangle.Strict
