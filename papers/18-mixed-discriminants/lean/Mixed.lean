module
public import Mixed.Bounds
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Real Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cap_spectral {A : Sq I} (hp : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (he : ∀ k, hp.isHermitian.eigenvalues k ≤ 1/c) :
    Contract (c • A) := by
  refine ⟨hp.smul hc.le,?_⟩
  let U : Sq I := hp.isHermitian.eigenvectorUnitary
  let a := hp.isHermitian.eigenvalues
  have hu : Orth U := by
    have hv : U ∈ Matrix.unitaryGroup I ℝ := hp.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  have hx : A = rep U a := by
    simpa [rep,U,a,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
      using hp.isHermitian.spectral_theorem
  have ha : c • A = rep U (c • a) := by
    conv_lhs => rw [hx]
    rw [rep,rep,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [ha,rep_le hu]
  exact rep_psd _ fun i => sub_nonneg.mpr ((le_div_iff₀' hc).mp (he i))

theorem barvinok [Nonempty I] (Q : I → Sq I) {α : ℝ} (hα : 1 ≤ α)
    (hp : ∀ i, (Q i).PosSemidef) (ht : ∀ i, (Q i).trace ≤ 1)
    (he : ∀ i k, (hp i).isHermitian.eigenvalues k ≤ α / Fintype.card I) :
    mixed Q ≤ exp (-(Fintype.card I:ℝ) + α * (2 + log (Fintype.card I))) := by
  have ha : 0 < α := by linarith
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have hc : 0 < (n:ℝ)/α := by positivity
  have hq (i : I) : Contract (((n:ℝ)/α) • Q i) := by
    apply cap_spectral (hp i) hc
    intro k
    rw [one_div,inv_div]
    exact he i k
  apply (capped Q _ (fun _ => hc) hq ht (fun _ => ⌈(n:ℝ)/α⌉₊) (fun _ => Nat.le_ceil _)).trans
  rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  exact exp_le_exp.mpr (rate hn hα)

theorem identity_value (I : Type*) [Fintype I] [DecidableEq I] :
    mixed (fun _ : I => (1 : Sq I)) = (Fintype.card I).factorial := by
  rw [mixed_eq,disc_det]
  have e (τ : Equiv.Perm I) : pick (fun _ => (1 : Sq I)) τ = (1 : Sq I).submatrix id τ := rfl
  simp_rw [e,det_permute',det_one,mul_one]
  change (∑ τ : Equiv.Perm I, signR τ * signR τ) = _
  simp [sign_sq,Fintype.card_perm]

theorem original {n : ℕ} (hn : 1 ≤ n) (Q : Fin n → Sq (Fin n)) {α : ℝ} (hα : 1 ≤ α)
    (hp : ∀ i, (Q i).PosSemidef) (ht : ∀ i, (Q i).trace = 1)
    (_hs : ∑ i, Q i = 1)
    (he : ∀ i k, (hp i).isHermitian.eigenvalues k ≤ α / n) :
    mixed Q ≤ exp (2*α) * (n:ℝ)^α * exp (-(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  have h := barvinok Q hα hp (fun i => (ht i).le) (by simpa using he)
  rw [Fintype.card_fin] at h
  apply h.trans_eq
  rw [rpow_def_of_pos hn',← exp_add,← exp_add]
  congr 1
  ring

theorem spectral_bound (U : I → Sq I) (a : I → I → ℝ)
    (hu : ∀ i, Orth (U i)) (ha : ∀ i, UnitRow (a i)) :
    0 ≤ mixed (family U a) ∧ mixed (family U a) ≤ exp (∑ i, value (a i) univ) := by
  rw [mixed_eq]
  exact bound_all I U a hu ha

theorem diagonal_case (M : Sq I) :
    mixed (fun i => diagonal (M i)) = M.permanent := by
  rw [mixed_eq,disc,← permanent_transpose M,permanent]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_eq_single τ]
  · simp only [diagonal_apply_eq,transpose_apply,← mul_assoc,sign_sq,one_mul]
  · intro σ _ h
    obtain ⟨i,hi⟩ := not_forall.mp (mt Equiv.ext h)
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hi]
  · simp

theorem identity_sharp (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    mixed (fun _ : I => (1 : Sq I)) =
      ∏ _ : I, ((Fintype.card I).factorial:ℝ) ^ (1/(Fintype.card I:ℝ)) := by
  have h : 0 < (Fintype.card I:ℝ) := by positivity
  rw [identity_value,Finset.prod_const,card_univ,← rpow_mul_natCast (by positivity)]
  rw [one_div_mul_cancel h.ne',rpow_one]

end Mixed
