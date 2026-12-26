module
public import AF.Affine

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Function Sum Complex
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {U : Sq I}
  {W : I → Sq I} {a : I → I → ℝ}

theorem pencil_sum (W : I → Sq I) (a : I → I → ℝ) (x : Key I → ℝ) :
    pencilAt W a (fun p => x p) =
      ∑ i, herm (W i) (fun j => a i j*x (inl (i,j))) := by
  apply sum_congr rfl
  intro i _
  rw [herm,rep_sum]
  exact sum_congr rfl fun j _ => by rw [block,smul_smul,ofReal_mul,mul_comm]

theorem herm_pos (hu : Orth U) {b : I → ℝ} (h : ∀ i, 0 < b i) : (herm U b).PosDef := by
  have hd : (diagonal fun i => (b i:ℂ)).PosDef :=
    PosDef.diagonal (fun i => by simp [h i])
  simpa [herm,rep] using pos_rot hd hu.tr

theorem pencil_pos [Nonempty I] (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j)
    {x : Key I → ℝ} (hx : ∀ p, 0 < x p) :
    (pencilAt W a (fun p => x p)).PosDef := by
  rw [pencil_sum]
  exact pos_total fun i => herm_pos (hW i) fun j => mul_pos (ha i j) (hx _)

omit [Fintype I] [DecidableEq I] in
theorem psd_total {J : Type} [Fintype J] {B : J → Sq I} (h : ∀ i, (B i).PosSemidef) :
    (∑ i, B i).PosSemidef := by
  classical
  have g (s : Finset J) : (∑ i ∈ s, B i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact .zero
    | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih
  exact g _

omit [DecidableEq I] in
theorem block_psd (W : I → Sq I) (ha : ∀ i j, 0 < a i j) (i j : I) :
    (block W a i j).PosSemidef := by
  exact (posSemidef_vecMulVec_self_star ((W i).col j)).smul
    (show (0:ℂ) ≤ a i j by simp [(ha i j).le])

theorem pencil_stable [Nonempty I] (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j) :
    Stable fun z => (pencilAt W a z).det := by
  intro z hz hd
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hp := (Complex.pos_iff.mp
    ((pencil_pos hW ha (x:=fun p => (z p).im) hz).dotProduct_mulVec_pos hv)).1
  have hi : (star v ⬝ᵥ (pencilAt W a z) *ᵥ v).im =
      (star v ⬝ᵥ (pencilAt W a (fun p => (z p).im)) *ᵥ v).re := by
    simp only [pencilAt,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,
      im_sum,re_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hn := (Complex.nonneg_iff.mp ((block_psd W ha i j).dotProduct_mulVec_nonneg v)).2
    simp [mul_im,mul_re,← hn]
  rw [← hi,he,dotProduct_zero,zero_im] at hp
  exact lt_irrefl _ hp

theorem omit_prod {z : I → ℂ} (hz : ∀ i, z i ≠ 0) :
    ∑ j, ∏ l ∈ univ.erase j, z l = (∏ l, z l) * ∑ j, (z j)⁻¹ := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← prod_erase_mul _ _ (mem_univ j),mul_assoc,mul_inv_cancel₀ (hz j),mul_one]

theorem partner_stable [Nonempty I] : Stable (partner (I:=I)) := by
  intro z hz
  apply prod_ne_zero_iff.mpr
  intro i _
  have hn (j : I) : z (inr (i,j)) ≠ 0 := fun h => by
    have t := hz (inr (i,j)); rw [h,zero_im] at t; exact lt_irrefl _ t
  rw [omit_prod hn]
  refine mul_ne_zero (prod_ne_zero_iff.mpr (fun l _ => hn l)) ?_
  have hg : (∑ j : I, (z (inr (i,j)))⁻¹).im < 0 := by
    rw [im_sum]
    apply Finset.sum_neg _ univ_nonempty
    intro j _
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hz _)) (normSq_pos.mpr (hn j))
  intro h; rw [h,zero_im] at hg; exact lt_irrefl _ hg

theorem target_good [Nonempty I] (hW : ∀ i, Orth (W i)) (ha : ∀ i j, 0 < a i j) :
    Good (targetPoly W a) := by
  refine ⟨?_,target_linear hW a,fun z hz =>
    mul_ne_zero (pencil_stable hW ha z hz) (partner_stable z hz),?_⟩
  · unfold targetPoly pencilAt partner
    apply Continuous.mul
    · apply Continuous.matrix_det; fun_prop
    · fun_prop
  intro z hz
  apply mul_nonneg
  · apply PosSemidef.det_nonneg
    exact psd_total fun i => psd_total fun j => (block_psd W ha i j).smul
      (show (0:ℂ) ≤ z (inl (i,j)) by simp [hz])
  exact prod_nonneg fun i _ => sum_nonneg fun j _ => prod_nonneg fun l _ =>
    by simp [hz]
