import Depth

/-! Identify the wave after two steps without any distance notation.
A vertex outside the pair fails to reach D precisely when every member
of D sends to it. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y i : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

theorem next_approach (r : V → V → Prop) (x y i : V) (D : Finset V) (n : ℕ) :
    i ∈ approaching r x y D (n+1) ↔ i ∈ approaching r x y D n ∨
      (i ≠ x ∧ ∃ j ∈ approaching r x y D n, r i j) := by
  simp [approaching,wave,rev]

theorem Single.first_approach (h : Single r x y) (k : Packed r) (hx : i ≠ x) (hy : i ≠ y) :
    i ∈ approaching r x y D 1 ↔ i ∈ D ∨ ∃ j ∈ D, r i j := by
  rw [next_approach]
  have iy : ¬r i y := fun e => hx ((h.flip k i).mp e)
  simp [approaching,wave,hx,hy,iy]

theorem Single.second_approach (h : Single r x y) (k : Packed r) (sub : D ⊆ firstNeighbors r y)
    (hx : i ≠ x) (hy : i ≠ y) :
    i ∈ approaching r x y D 2 ↔ ∃ u ∈ D, ¬r u i := by
  rw [next_approach,h.first_approach k hx hy]
  constructor
  · rintro ((hi|⟨u,hu,iu⟩)|⟨_,j,hj,ij⟩)
    · exact ⟨i,hi,k.oriented.loopless _⟩
    · exact ⟨u,hu,k.oriented.asymmetric iu⟩
    have jx : j ≠ x := fun e => disjoint_left.mp
      (wave_avoids (rev r) (h.starts k sub) 1) hj (mem_singleton.mpr e)
    have jy : j ≠ y := by
      rintro rfl
      exact hx ((h.flip k _).mp ij)
    rcases (h.first_approach k jx jy).mp hj with m|⟨u,hu,ju⟩
    · exact ⟨j,m,k.oriented.asymmetric ij⟩
    exact ⟨u,hu,fun ui => k.free ⟨i,j,u,ij,ju,ui⟩⟩
  rintro ⟨u,hu,ui⟩
  by_cases e : u = i
  · exact .inl (.inl (e ▸ hu))
  by_cases iu : r i u
  · exact .inl (.inr ⟨u,hu,iu⟩)
  obtain ⟨j,ij,ju⟩ := k.via (mem_neutral.mpr ⟨e,iu,ui⟩)
  have jy : j ≠ y := by
    rintro rfl
    exact hx ((h.flip k _).mp ij)
  have jx : j ≠ x := by
    rintro rfl
    exact different k.oriented (mem_firstNeighbors.mp (sub hu)) ((h _).mp ju).symm
  exact .inr ⟨hx,j,(h.first_approach k jx jy).mpr (.inr ⟨u,hu,ju⟩),ij⟩

def crossInto (r : V → V → Prop) (x : V) (D : Finset V) :=
  (incoming r x).filter fun i => ∃ j ∈ D, r i j

def unguardedU (r : V → V → Prop) (y : V) (D : Finset V) :=
  (firstNeighbors r y).filter fun v => v ∉ D ∧ ∀ j ∈ D, ¬r v j

def commonU (r : V → V → Prop) (y : V) (D : Finset V) :=
  (firstNeighbors r y).filter fun v => ∀ j ∈ D, r j v

theorem Single.first_sets (h : Single r x y) (k : Packed r) (sub : D ⊆ firstNeighbors r y) :
    sourcesAt r x y D 1 = crossInto r x D ∧ remainingAt r x y D 1 = unguardedU r y D := by
  constructor
  · ext i
    simp only [sourcesAt,crossInto,mem_inter,mem_filter,mem_incoming]
    apply and_congr_right
    intro ix
    have ny : i ≠ y := by rintro rfl;exact k.oriented.asymmetric h.edge ix
    have ni : i ∉ D := fun hi => k.free ⟨x,y,i,h.edge,mem_firstNeighbors.mp (sub hi),ix⟩
    rw [h.first_approach k (different k.oriented ix) ny,or_iff_right ni]
  ext i
  simp only [remainingAt,unguardedU,mem_sdiff,mem_filter,mem_firstNeighbors]
  apply and_congr_right
  intro yi
  have nx : i ≠ x := by rintro rfl;exact k.oriented.asymmetric h.edge yi
  rw [h.first_approach k nx (different k.oriented yi).symm]
  simp

theorem Single.second_sets (h : Single r x y) (k : Packed r) (sub : D ⊆ firstNeighbors r y) :
    sourcesAt r x y D 2 = uncovered r x D ∧ remainingAt r x y D 2 = commonU r y D := by
  constructor
  · ext i
    rw [sourcesAt,mem_inter,mem_incoming,mem_uncovered]
    constructor
    · rintro ⟨ix,hi⟩
      have ny : i ≠ y := by rintro rfl;exact k.oriented.asymmetric h.edge ix
      obtain ⟨u,hu,ui⟩ := (h.second_approach k sub (different k.oriented ix) ny).mp hi
      exact ⟨u,hu,ix,ui⟩
    rintro ⟨u,hu,ix,ui⟩
    have ny : i ≠ y := by rintro rfl;exact k.oriented.asymmetric h.edge ix
    exact ⟨ix,(h.second_approach k sub (different k.oriented ix) ny).mpr ⟨u,hu,ui⟩⟩
  ext i
  simp only [remainingAt,commonU,mem_sdiff,mem_filter,mem_firstNeighbors]
  apply and_congr_right
  intro yi
  have nx : i ≠ x := by rintro rfl;exact k.oriented.asymmetric h.edge yi
  rw [h.second_approach k sub nx (different k.oriented yi).symm]
  simp

theorem Single.subset_bound (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : D ⊆ firstNeighbors r y) (small : uncovered r x D ≠ incoming r x) :
    excessL r p a x + 3*weight p (crossInto r x D) + 2*weight p (commonU r y D) ≤
      2*weight p (uncovered r x D) + 3*weight p (unguardedU r y D) := by
  obtain ⟨a1,b1⟩ := h.first_sets k sub
  obtain ⟨a2,b2⟩ := h.second_sets k sub
  have e := h.advance k l sub 1 (by rwa [a2])
  rw [a1,b1,a2,b2] at e
  exact e

end
end Triangle.Strict
