module
public import Ratio

@[expose] public section
noncomputable section
namespace Independent
open Finset Matrix

def admissible {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ (∀ i, P i i = 1) ∧ (∀ i j, 0 < P i j) ∧
  ∃ h : P.IsHermitian, (univ.filter (fun i => h.eigenvalues i > 0)).card ≤ 1

theorem spectral {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    admissible P ↔ Ratios.Normalized P := by
  constructor
  · rintro ⟨_,hd,he,h,hc⟩
    exact ⟨he,hd,h,fun i j hi hj => card_le_one.mp hc i (mem_filter.mpr ⟨mem_univ i,hi⟩)
      j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩
  · intro hP
    obtain ⟨he,hd,h,hc⟩ := hP
    refine ⟨?_,hd,he,h,card_le_one.mpr ?_⟩
    · ext i j
      simpa using h.apply i j
    · exact fun i hi j hj => hc i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem original_question (C : ℝ) :
    ∃ (n : ℕ) (_ : n > 0) (α : Fin n → Fin n → ℝ),
      (∑ i, ∑ j ∈ Ioi i, α i j) = -1 ∧
      let constants := {b : ℝ | b > 0 ∧
        ∀ P : Matrix (Fin n) (Fin n) ℝ, admissible P →
          (∏ i, ∏ j ∈ Ioi i, Real.rpow (P i j) (α i j)) ≤ b}
      constants.Nonempty ∧ sInf constants > C := by
  obtain ⟨n,hn,a,ha,hb,he⟩ := Ratios.unbounded_optima C
  have h (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext j; simp
  refine ⟨n,hn,a,by simpa only [h] using ha,?_⟩
  simp only [h,spectral]
  exact ⟨hb,he⟩
