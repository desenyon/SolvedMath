module
public import N.Reduction

@[expose] public section
noncomputable section
namespace Lines
open Set Module

theorem obstruction {d s : ℕ} (hd : 2 ≤ d) (hs : start d ≤ s) [Fintype (FieldAt d s)] :
    let K := FieldAt d s
    let M := geom d K
    ¬M.Indep univ ∧
      (∃ X Y, M.Indep X ∧ M.Indep Y ∧ X ∪ Y = univ) ∧
      (∀ R, Covers M R → (radix d ^ s)^(d-1) * Fintype.card (Pt d K) ≤ R.ncard) ∧
      (∀ (A : Type) (f : Pt d K → A), (∀ X, InjOn f X → M.Indep X) →
        ∃ x, (radix d ^ s)^(d-1) ≤ ({y | f y = f x} : Set _).ncard) := by
  dsimp only
  have q := count_field hs
  have e : ∀ R, Covers (geom d (FieldAt d s)) R →
      (radix d ^ s)^(d-1) * Fintype.card (Pt d (FieldAt d s)) ≤ R.ncard := by
    intro R h
    simpa only [q] using edges (by omega : 1 ≤ d) h
  refine ⟨?_,pair (cost_half q hs),e,classes _ _ e⟩
  intro h
  exact dependent (0,0) (h.subset (subset_univ _))
