import Frontier

/-! Consequences of the optimized tests for a minimum failure.
At the three-sevenths boundary all valid laws on a given smaller
table induce the same original unit-weight expectation. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
open Joint
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {k : ℝ}

theorem Least.proj_table (b : Least r w) (hx : x ∈ ground r) : Table (rightRows r x) :=
  b.table.project (b.still_live hx) (erase_subset _ _)

theorem Least.three (b : Least r w) (hx : x ∈ ground r) : Possible r x 3 := by
  obtain ⟨q,p,c,l,_⟩ := b.laws hx
  exact ⟨p,q,l,c,fun u h => start ⟨b.table,h⟩ (b.proj_table hx) l c⟩

theorem Least.rejected (b : Least r w) (hx : x ∈ ground r)
    (hk : 3 ≤ k) (m : ∀ i ∈ ground r, (2*k+1)*freq r w i < k*size w) :
    ¬Possible r x k := by
  intro h
  obtain ⟨y,hy,g⟩ := h.bound b.table hx b.mass hk
  linarith only [g,m y hy,variation_nonneg r w x]

theorem Least.four_or_tests (b : Least r w) :
    (∃ y ∈ ground r, 4*size w ≤ 9*freq r w y) ∨
      ∀ x ∈ ground r, ∃ u, Mass r u ∧ FailureTest r x 4 u := by
  by_cases win : ∃ y ∈ ground r, 4*size w ≤ 9*freq r w y
  · exact Or.inl win
  push Not at win
  right
  intro a ha
  apply (possible_dual b.table (b.lower_table ha) (b.proj_table ha) _).mp
  exact b.rejected ha (by norm_num) (fun y hy => by linarith only [win y hy])

theorem Boundary.threshold (b : Boundary r w) (hx : x ∈ ground r) (hk : 3 ≤ k) :
    Possible r x k ↔ k = 3 := by
  refine ⟨fun h => le_antisymm ?_ hk,by rintro rfl; exact b.three hx⟩
  obtain ⟨i,_⟩ := b.table.top
  have wp : 0 < size w := (b.all_pos i).trans_le
    (single_le_sum (s := univ) (f := w) (fun j _ => b.mass.pos j) (mem_univ i))
  obtain ⟨y,hy,l⟩ := h.bound b.table hx b.mass hk
  apply le_of_mul_le_mul_right _ wp
  linarith only [l,variation_nonneg r w x,b.regular hy,congrArg
    (fun a : ℝ => k*a) (b.regular hy)]

theorem Boundary.unit_mix (b : Boundary r w) (hx : x ∈ ground r)
    {p q} (l : Common (leftRows r x) p) (c : Common (rightRows r x) q) :
    countIn r univ x + 2*mean (ground (leftRows r x)) p (countIn r univ) +
      4*mean (kept r x) q (countIn r univ) = 3*(univ : Finset X).card := by
  have pin : Anchored r x (blend r x q p) := by
    refine ⟨blend_law hx c l,?_,?_⟩
    · have n : x ∉ ground (lowerRow r x) := fun a => notMem_erase _ _ (lower_ground r x a)
      norm_num [blend,onSet,n,kept]
    intro u m
    rw [blend_mean hx]
    exact Rows.two_laws ⟨b.table,m⟩ (b.proj_table hx) c l
  have k := b.one_unit pin
  rw [blend_mean hx] at k
  exact k

theorem Boundary.agree (b : Boundary r w) (hx : x ∈ ground r)
    {p p' q q'} (l : Common (leftRows r x) p) (l' : Common (leftRows r x) p')
    (c : Common (rightRows r x) q) (c' : Common (rightRows r x) q') :
    mean (ground (leftRows r x)) p (countIn r univ) =
      mean (ground (leftRows r x)) p' (countIn r univ) ∧
    mean (kept r x) q (countIn r univ) = mean (kept r x) q' (countIn r univ) := by
  constructor
  · linarith only [b.unit_mix hx l c,b.unit_mix hx l' c]
  linarith only [b.unit_mix hx l c,b.unit_mix hx l c']
end
end Frankl
