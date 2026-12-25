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

/-- One interpolation constraint, with an input chosen from a family of probes.
The output polynomial agrees with its predecessor on all earlier samples. -/
theorem extend_zero {s : Finset X} (hs : Free P s) {f : X → ℝ} (hf : f ∈ P)
    (hz : ∀ z ∈ s, f z = 0) {p : X → ℝ} (hp : p ∈ P)
    {x : X} (hne : f x ≠ 0) :
    ∃ (a : ℝ), x ∉ s ∧ Free P (insert x s) ∧
      (p + a • f) ∈ P ∧ (p + a • f) x = 0 ∧
      (∀ z ∈ s, (p + a • f) z = p z) ∧ |a| * |f x| = |p x| := by
  refine ⟨-(p x / f x),fun h => hne (hz x h),hs.add_sample hf hz hne,
    P.add_mem hp (P.smul_mem _ hf),?_,?_,?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hne,
      add_neg_cancel]
  · intro z h
    simp [hz z h]
  · rw [← abs_mul, neg_mul, div_mul_cancel₀ _ hne, abs_neg]

/-- Pick a probe that witnesses the lower bound supplied by a signed average. -/
theorem pick_probe {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (σ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 1) :
    ∃ i, |∑ j, σ j * v j| ≤ Fintype.card ι * |v i| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  refine ⟨i,(abs_sum_le_sum_abs _ _).trans ?_⟩
  calc
    _ ≤ ∑ _j : ι, |v i| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ j)).trans (hi j hj)
    _ = _ := by simp

end Weight
