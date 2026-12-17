import Extremes

/-! A quantitative reduction of the unrestricted conjecture. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V}

def Pattern (r : X → Finset V) (w : X → ℝ) (x : V) : Prop :=
  ∃ y z, ChoiceAt r w x y ∧ 7 * joint r w x y ≤ size w ∧
      3 * size w ≤ 14 * joint r w x z ∧ Triggers r x y z ∧
      (¬∃ i, r i = (kept r x).erase y) ∧ (∃ i, r i = (kept r x).erase z) ∧
      (∀ i : Views r x, Original r x i → y ∉ i.val → 0 < upperAt r w x i →
         lowerAt r w x i = upperAt r w x i) ∧
      (∀ i : Views r x, ¬Original r x i → y ∈ i.val → 0 < upperAt r w x i → z ∈ i.val)

theorem Boundary.pattern (b : Boundary r w) (hx : x ∈ ground r) : Pattern r w x := by
  obtain ⟨y,h,d⟩ := b.sparse hx
  obtain ⟨p,c,z,hz,pos,big⟩ := b.direction hx
  have l : 3 * size w ≤ 14 * joint r w x z := by linarith only [b.regular hx,big]
  have ne : z ≠ y := by
    rintro rfl
    obtain ⟨a,e⟩ := b.table.top
    have t := b.top_positive
    rw [← e,b.table.at_present] at t
    have wp : 0 < size w := t.trans_le (single_le_sum (s := univ) (f := w)
      (fun i _ => b.mass.pos i) (mem_univ a))
    linarith only [d,l,wp]
  exact ⟨y,z,h,d,l,⟨mem_erase.mpr ⟨ne,hz⟩,b.covers h d c hz pos⟩,
    b.no_double h,b.double h c hz pos ne,fun _ => b.tied h,fun _ => b.belongs h c hz pos⟩

structure Refined (r : X → Finset V) (w : X → ℝ) : Prop extends Narrow r w where
  quantitative : ∀ x ∈ ground r, ∀ y ∈ kept r x, ∃ z ∈ kept r x,
    3*size w + savings r w x y + score (lowerRow r x) (testWeight r w x) y ≤
      freq r w x + 2*freq r w y + 4*freq r w z
  bound : ∃ y ∈ ground r, 3 * size w ≤ 7 * freq r w y
  alternatives : (∃ y ∈ ground r, 3 * size w < 7 * freq r w y) ∨
    ∀ x ∈ ground r, 7 * freq r w x = 3 * size w ∧ Pattern r w x

theorem Least.refined (b : Least r w) : Refined r w := by
  refine ⟨b.narrow,fun _ hx _ => b.gain hx,b.three_sevenths,?_⟩
  by_cases h : ∃ y ∈ ground r, 3 * size w < 7 * freq r w y
  · exact Or.inl h
  push Not at h
  let k : Boundary r w := ⟨b,h⟩
  exact Or.inr (fun _ hx => ⟨k.regular hx,k.pattern hx⟩)

def SeventhsCase : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℝ),
    Refined r w → ∃ y ∈ ground r, size w ≤ 2 * freq r w y

theorem sevenths_iff : Conjecture ↔ SeventhsCase := by
  constructor
  · intro h V X _ _ r w k
    obtain ⟨y,hy,g⟩ := real_iff.mp h V X r w k.table k.mass
    rw [score_freq] at g
    exact ⟨y,hy,sub_nonneg.mp g⟩
  intro h
  by_contra hn
  obtain ⟨V,X,d,f,r,w,b⟩ := choose_least hn
  obtain ⟨y,hy,z⟩ := h V X r w b.refined
  have bad := b.rare y hy
  rw [score_freq] at bad
  exact bad.not_ge (sub_nonneg.mpr z)
end
end Frankl
