module
public import M.Sharp
public import M.Threshold
public import M.Trace

@[expose] public section
noncomputable section
namespace Bases
open Finset Equiv Matrix Module Real
open scoped ComplexOrder
variable {K H T G V : Type} [Fintype K] [DecidableEq K] [Fintype H] [Fintype T]
  [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {A : Matrix K K ℂ} {c : H → Perm K} {B : T → Finset K} {w : T → ℝ} {α : ℝ}

theorem row_product {p : ℕ} (hp : threshold ≤ p) (ha : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    0 < A.permanent.re ∧ (∏ i, ∑ j, ‖A i j‖ ^ p) ≤ A.permanent.re ^ 2 :=
  corr_power (valid hp) ha hu

theorem fractional (ha : A.PosSemidef) (h : Packing (fun g i => c g i) B w α)
    (hα : 0 ≤ α) (hn : (threshold:ℝ)*α ≤ 1) :
    absSum A c ≤ diagMass A ^ (1-2*α) * A.permanent.re ^ (2*α) ∧
    diagMass A ^ (1-2*α) * A.permanent.re ^ (2*α) ≤ A.permanent.re :=
  packed_bound (valid le_rfl) hα hn h ha

omit [Fintype H] [Fintype K] in
theorem subpacking {L : Type} (h : Packing (fun g i => c g i) B w α)
    {f : L → H} (hf : Function.Injective f) :
    Packing (fun g i => c (f g) i) B w α :=
  ⟨fun t _ _ he => hf (h.det t _ _ he),h.nonneg,h.total,h.bound⟩

theorem disjoint_bases [Nonempty T] (ha : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hd : ∀ t, Determines (fun g i => c g i) (B t))
    (hj : ∀ i t u, i ∈ B t → i ∈ B u → t = u) (ht : threshold ≤ Fintype.card T) :
    absSum A c ^ Fintype.card T ≤ A.permanent.re ^ 2 := by
  have hT : 0 < (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : (threshold:ℝ)*(Fintype.card T:ℝ)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ hT,one_mul]
    exact_mod_cast ht
  have he := (fractional ha (disjoint_packing hd hj) (by positivity) hn).1
  have hD : diagMass A = 1 := by simp [diagMass,hu]
  rw [hD,Real.one_rpow,one_mul,show (2:ℝ) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast_mul (permanent_real ha).2] at he
  have hz : 0 ≤ absSum A c := by unfold absSum; positivity
  apply le_trans (pow_le_pow_left₀ hz he _)
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) Fintype.card_ne_zero]

theorem character_dominance {d : G → Perm K} (ha : A.PosSemidef)
    (h : Packing (fun g i => d g i) B w α) (hα : 0 ≤ α) (hn : (threshold:ℝ)*α ≤ 1)
    (ρ : G →* Module.End ℂ V) :
    ‖gmf A d (character ρ)‖ ≤ (finrank ℂ V:ℝ) * envelope A α ∧
    (finrank ℂ V:ℝ) * envelope A α ≤ (finrank ℂ V:ℝ) * A.permanent.re := by
  obtain ⟨h₁,h₂⟩ := fractional ha h hα hn
  exact ⟨(gmf_bound ha d ρ).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),
    mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

theorem transitive_packing [Nonempty K] {d : G →* Perm K} (ht : Transitive d)
    {s : Finset K} (hd : Determines (fun g i => d g i) s)
    (hn : threshold*s.card ≤ Fintype.card K) :
    Packing (fun g i => d g i) (translates d s) (uniform G) (s.card / (Fintype.card K:ℝ)) ∧
    (threshold:ℝ)*(s.card / (Fintype.card K:ℝ)) ≤ 1 := by
  refine ⟨group_packing ht hd,?_⟩
  have hK : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [←mul_div_assoc,div_le_iff₀ hK,one_mul]
  exact_mod_cast hn

theorem transitive_bound [Nonempty K] {d : G →* Perm K} (ht : Transitive d)
    {s : Finset K} (hd : Determines (fun g i => d g i) s)
    (hn : threshold*s.card ≤ Fintype.card K) (ha : A.PosSemidef) :
    absSum A d ≤ envelope A (s.card / (Fintype.card K:ℝ)) ∧
      envelope A (s.card / (Fintype.card K:ℝ)) ≤ A.permanent.re := by
  obtain ⟨h,h'⟩ := transitive_packing ht hd hn
  exact fractional ha h (by positivity) h'

theorem transitive_character [Nonempty K] {d : G →* Perm K} (ht : Transitive d)
    {s : Finset K} (hd : Determines (fun g i => d g i) s)
    (hn : threshold*s.card ≤ Fintype.card K) (ha : A.PosSemidef)
    (ρ : G →* Module.End ℂ V) :
    ‖gmf A d (character ρ)‖ ≤ (finrank ℂ V:ℝ) * envelope A (s.card / (Fintype.card K:ℝ)) ∧
    (finrank ℂ V:ℝ) * envelope A (s.card / (Fintype.card K:ℝ)) ≤
      (finrank ℂ V:ℝ) * A.permanent.re := by
  obtain ⟨h,h'⟩ := transitive_packing ht hd hn
  exact character_dominance ha h (by positivity) h' ρ

end Bases
