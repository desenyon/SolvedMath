module
public import FixedRank

@[expose] public section
noncomputable section
namespace Independent
open Finset Matrix

def domain {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.IsSymm ∧ (∀ i, P i i = 1) ∧ (∀ i j, 0 < P i j) ∧
  ∃ h : P.IsHermitian, (univ.filter (fun i => h.eigenvalues i > 0)).card ≤ 1

theorem domain_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    domain P ↔ Ratios.Normalized P := by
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

theorem fixed_rank (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ C ≤ Real.exp 2 * ((r:ℝ)-1) ∧
    ∀ (n : ℕ) (α : Fin n → Fin n → ℝ),
      (∑ i, ∑ j ∈ Ioi i, α i j) = -1 →
      (∃ b : ℝ, 0 < b ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, domain Q →
        (∏ i, ∏ j ∈ Ioi i, Real.rpow (Q i j) (α i j)) ≤ b) →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, domain P → P.rank ≤ r →
        (∏ i, ∏ j ∈ Ioi i, Real.rpow (P i j) (α i j)) ≤ C := by
  have h : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  refine ⟨_,mul_pos (Real.exp_pos _) (sub_pos.mpr h),le_rfl,?_⟩
  intro n α
  have he (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext j; simp
  simp only [he,domain_iff]
  intro hs hb P hp hP
  obtain ⟨b,hb,hh⟩ := hb
  exact Fixed.rank_bound ⟨b,hb,fun Q hQ _ => hh Q hQ⟩ hs hp hr hP
