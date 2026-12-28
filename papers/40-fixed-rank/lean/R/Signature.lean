module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Ratios
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ

def Normalized (P : Mat ι) : Prop :=
    (∀ i j, 0 < P i j) ∧ (∀ i, P i i = 1) ∧
    ∃ h : P.IsHermitian, ∀ i j, 0 < h.eigenvalues i → 0 < h.eigenvalues j → i = j

def Plane (P : Mat ι) := ∃ w : ι → ℝ, ∀ v : ι → ℝ, w ⬝ᵥ v = 0 → v ⬝ᵥ P *ᵥ v ≤ 0

theorem decomp {P : Mat ι} (h : P.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ P *ᵥ v = ∑ i, h.eigenvalues i * ((h.eigenvectorUnitary : Mat ι)ᵀ *ᵥ v) i ^ 2 := by
  let U : Mat ι := h.eigenvectorUnitary
  have e : P = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      h.spectral_theorem
  conv_lhs => rw [e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct]
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  dsimp [U]; ring

theorem plane_spectral {P : Mat ι} (h : P.IsHermitian) (hp : Plane P)
    (i j : ι) (hi : 0 < h.eigenvalues i) (hj : 0 < h.eigenvalues j) : i = j := by
  obtain ⟨w,hw⟩ := hp
  let U : Mat ι := h.eigenvectorUnitary
  have he : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  let a := w ᵥ* U
  have ht (v : ι → ℝ) (hv : a ⬝ᵥ v = 0) : ∑ l, h.eigenvalues l * v l ^ 2 ≤ 0 := by
    have hh := hw (U *ᵥ v) (by rw [dotProduct_mulVec]; exact hv)
    rw [decomp h, mulVec_mulVec, he, one_mulVec] at hh
    exact hh
  have hn : a i ≠ 0 := by
    intro h0
    have hh := ht (Pi.single i 1) (by rw [dotProduct_single,h0,zero_mul])
    simp [Pi.single_apply] at hh
    linarith
  by_contra hij
  have hx := ht (a i • Pi.single j 1 - a j • Pi.single i 1)
    (by rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,
      dotProduct_single,smul_eq_mul,smul_eq_mul]; ring)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx
  have hm (k : ι) : (a i * (Pi.single j 1 : ι → ℝ) k - a j * (Pi.single i 1 : ι → ℝ) k)^2 =
      if k = i then a j ^ 2 else if k = j then a i ^ 2 else 0 := by
    by_cases hki : k = i
    · subst k; simp [hij]
    by_cases hkj : k = j
    · subst k; simp [Ne.symm hij]
    simp [hki,hkj]
  simp_rw [hm] at hx
  have hf : (∑ k, h.eigenvalues k * (if k = i then a j ^ 2 else if k = j then a i ^ 2 else 0)) =
      h.eigenvalues i * a j ^ 2 + h.eigenvalues j * a i ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single_of_mem j (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩)]
    · simp [Ne.symm hij]
    · intro k hk hkj; simp [(mem_erase.mp hk).1,hkj]
  rw [hf] at hx
  exact (not_lt_of_ge hx) (add_pos_of_nonneg_of_pos (mul_nonneg hi.le (sq_nonneg _))
    (mul_pos hj (sq_pos_of_ne_zero hn)))

theorem normalized_of_plane {P : Mat ι} (hp : ∀ i j, 0 < P i j)
    (hd : ∀ i, P i i = 1) (hs : ∀ i j, P i j = P j i) (h : Plane P) : Normalized P := by
  have ha : P.IsHermitian := by
    ext i j
    simp [hs j i]
  exact ⟨hp, hd, ha, plane_spectral ha h⟩
