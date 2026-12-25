module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace Weight
open Finset
variable {X : Type*} [DecidableEq X] {P : Submodule ℝ (X → ℝ)}

/-- Arbitrary real values may be prescribed on the sample. -/
def Free (P : Submodule ℝ (X → ℝ)) (s : Finset X) : Prop :=
  ∀ y : X → ℝ, ∃ p ∈ P, ∀ x ∈ s, (p : X → ℝ) x = y x

omit [DecidableEq X] in
theorem free_empty (P : Submodule ℝ (X → ℝ)) : Free P ∅ :=
  fun _ => ⟨0, P.zero_mem, by simp⟩

theorem Free.add_sample {s : Finset X} (hs : Free P s) {f : X → ℝ} (hf : f ∈ P)
    (hz : ∀ z ∈ s, f z = 0) {x : X} (hne : f x ≠ 0) : Free P (insert x s) := by
  intro y
  obtain ⟨p,hp,hpy⟩ := hs y
  refine ⟨p + ((y x - p x)/f x) • f, P.add_mem hp (P.smul_mem _ hf), ?_⟩
  intro z h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases mem_insert.mp h with rfl|hu
  · rw [div_mul_cancel₀ _ hne]
    ring
  · rw [hz z hu, mul_zero, add_zero, hpy z hu]

end Weight
