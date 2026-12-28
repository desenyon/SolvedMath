module
public import C.Signature

@[expose] public section
noncomputable section
namespace LongCycles
open Matrix Real Finset
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Mat ι}

theorem realize (hp : P.PosSemidef) : ∃ v : ι → EuclideanSpace ℝ ι, ∀ i j, ⟪v i,v j⟫ = P i j := by
  let h := hp.1
  let U : Mat ι := h.eigenvectorUnitary
  have e : P = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.spectral_theorem
  refine ⟨fun i => WithLp.toLp 2 (fun j => U i j * √(h.eigenvalues j)),fun i j => ?_⟩
  conv_rhs => rw [e,mul_apply]
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro k _
  simp only [Real.inner_apply,mul_diagonal,transpose_apply]
  linarith only [congrArg (fun t => U i k*U j k*t) (sq_sqrt (hp.eigenvalues_nonneg k))]

theorem reverse_sq (hp : Lorentz P) {w : ι → ℝ} (hw : w ⬝ᵥ P *ᵥ w = 1) (v : ι → ℝ) :
    v ⬝ᵥ P *ᵥ v ≤ (v ⬝ᵥ P *ᵥ w)^2 := by
  obtain ⟨l,hl⟩ := hp.plane
  have hn : l ⬝ᵥ w ≠ 0 := by intro h; linarith [hl w h]
  let a := (l ⬝ᵥ v)/(l ⬝ᵥ w)
  have hs : Pᵀ = P := by ext i j; exact hp.sym j i
  have he : w ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  have ht := hl (v-a • w) (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]; unfold a; field_simp; ring)
  rw [sub_dotProduct,mulVec_sub,mulVec_smul,smul_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,hw,he,smul_eq_mul,smul_eq_mul,smul_eq_mul] at ht
  linarith only [ht,sq_nonneg (a-v ⬝ᵥ P *ᵥ w)]

theorem disk (hp : Lorentz P) {w : ι → ℝ} (hw : w ⬝ᵥ P *ᵥ w = 1)
    (hw' : ∀ i, 0 < (P *ᵥ w) i) {d : ι → ℝ} (hd : 0 ≤ d) :
    ∃ x : ι → EuclideanSpace ℝ ι, ∀ i j,
      (P *ᵥ w) i * (P *ᵥ w) j * (1-⟪x i,x j⟫) = P i j - diagonal d i j := by
  let a := P *ᵥ w
  let G := vecMulVec a a - P
  have hg : G.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · ext i j
      simp [G,vecMulVec,hp.sym j i,mul_comm (a j)]
    · unfold G; rw [show star v = v by simp,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,
        dotProduct_smul,dotProduct_comm a]
      change 0 ≤ (v ⬝ᵥ a)*(v ⬝ᵥ a) - _
      rw [← sq]
      exact sub_nonneg.mpr (reverse_sq hp hw v)
  have hdiag : (diagonal d).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
    · ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [h,Ne.symm h]
    rw [show star v = v by simp,dotProduct]
    exact sum_nonneg fun i _ => by rw [mulVec_diagonal]; nlinarith [mul_nonneg (show 0 ≤ d i from hd i) (sq_nonneg (v i))]
  obtain ⟨v,hv⟩ := realize (hg.add hdiag)
  refine ⟨fun i => (a i)⁻¹ • v i,fun i j => ?_⟩
  change a i*a j*(1-_) = _
  rw [real_inner_smul_left,real_inner_smul_right,hv,Matrix.add_apply]; unfold G; rw [Matrix.sub_apply,vecMulVec_apply]
  have hi : 0 < a i := hw' i
  have hj : 0 < a j := hw' j
  field_simp
  ring
