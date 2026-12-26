module
public import AF.Upper

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Complex Metric
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Sq I} {M B : Sq I}

omit [DecidableEq I] in
theorem trace_strict (h : B.PosDef) (hm : M ≠ 0) : 0 < tr (Mᴴ * B * M) := by
  have hv : ∃ j, M.col j ≠ 0 := by
    by_contra! hh
    exact hm (by ext i j; exact congrFun (hh j) i)
  obtain ⟨j,hj⟩ := hv
  rw [tr_sum]
  apply sum_pos'
  · intro i _
    exact (Complex.nonneg_iff.mp
      ((h.posSemidef.conjTranspose_mul_mul_same M).diag_nonneg (i:=i))).1
  refine ⟨j,mem_univ _,?_⟩
  rw [Matrix.mul_assoc]
  exact (Complex.pos_iff.mp (h.dotProduct_mulVec_pos hj)).1

def fee (A : I → Sq I) (M : Sq I) := ∏ i, tr (Mᴴ * A i * M)
def ratio (A : I → Sq I) (M : Sq I) := normSq M.det / fee A M

omit [DecidableEq I] in
theorem fee_pos (h : ∀ i, (A i).PosDef) (hm : M ≠ 0) : 0 < fee A M :=
  prod_pos fun i _ => trace_strict (h i) hm

theorem homogeneous (A : I → Sq I) (M : Sq I) {c : ℂ} (hc : c ≠ 0) :
    ratio A (c • M) = ratio A M := by
  have hh (i) : tr ((c • M)ᴴ * A i * (c • M)) = normSq c * tr (Mᴴ * A i * M) := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul,star_def,mul_conj,tr_scale]
  rw [ratio,ratio,det_smul,map_mul,map_pow]
  unfold fee
  simp_rw [hh]
  rw [prod_mul_distrib,prod_const,card_univ,mul_div_mul_left _ _ (pow_ne_zero _
    (normSq_pos.mpr hc).ne')]

theorem maximize [Nonempty I] (h : ∀ i, (A i).PosDef) :
    ∃ M : Sq I, M.det ≠ 0 ∧ ∀ N : Sq I, N ≠ 0 → ratio A N ≤ ratio A M := by
  let E := I → I → ℂ
  let S := sphere (0 : I → I → ℂ) 1
  have hs (v : I → I → ℂ) (hv : v ∈ S) : Matrix.of v ≠ 0 := by
    intro e
    have he : v = 0 := by funext i j; exact congrArg (fun M : Sq I => M i j) e
    simp [S,he] at hv
  have hc : Continuous (fun v : I → I → ℂ => Matrix.of v) := by
    apply continuous_matrix
    intro i j; simp only [of_apply]; fun_prop
  have hr : ContinuousOn (fun v => ratio A (Matrix.of v)) S := by
    apply ContinuousOn.div
    · exact (continuous_normSq.comp hc.matrix_det).continuousOn
    · unfold fee tr
      apply Continuous.continuousOn
      fun_prop
    exact fun v hv => (fee_pos h (hs v hv)).ne'
  have scale (N : Sq I) (hn : N ≠ 0) :
      ∃ v ∈ S, ratio A (Matrix.of v) = ratio A N := by
    let u := Matrix.of.symm N
    have hu : u ≠ 0 := fun h => hn (by ext i j; exact congrFun (congrFun h i) j)
    refine ⟨(↑‖u‖ : ℂ)⁻¹ • u,?_,?_⟩
    · rw [show S = sphere (0 : I → I → ℂ) 1 from rfl,mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hu
    exact homogeneous A N (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)))
  obtain ⟨v,hv,he⟩ := scale 1 one_ne_zero
  obtain ⟨u,hu,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨v,hv⟩ hr
  refine ⟨Matrix.of u,?_,?_⟩
  · have hp : 0 < ratio A 1 := div_pos (by simp) (fee_pos h one_ne_zero)
    rw [← he] at hp
    have hh := hp.trans_le (hmax hv)
    intro e
    change 0 < ratio A (Matrix.of u) at hh
    simp [ratio,e] at hh
  intro N hn
  obtain ⟨w,hw,he'⟩ := scale N hn
  rw [← he']
  exact hmax hw

def transform (A : I → Sq I) (M : Sq I) (i : I) := normal (Mᴴ * A i * M)

theorem congr_pos (h : B.PosDef) (hm : M.det ≠ 0) : (Mᴴ * B * M).PosDef :=
  h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm)))

theorem transform_pos [Nonempty I] (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) (i : I) :
    (transform A M i).PosDef := normal_pos (congr_pos (h i) hm)

theorem transform_trace [Nonempty I] (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) (i : I) :
    tr (transform A M i) = 1 := normal_trace (congr_pos (h i) hm)

theorem fee_mul [Nonempty I] (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0) (N : Sq I) :
    fee A (M*N) = fee A M * fee (transform A M) N := by
  unfold fee
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← tr_scale,← Matrix.smul_mul,← Matrix.mul_smul,
    transform,normal_restore (congr_pos (h i) hm)]
  simp [Matrix.mul_assoc]

theorem optimal [Nonempty I] (h : ∀ i, (A i).PosDef) (hm : M.det ≠ 0)
    (hmax : ∀ N : Sq I, N ≠ 0 → ratio A N ≤ ratio A M) (N : Sq I) (hn : N.det ≠ 0) :
    normSq N.det ≤ fee (transform A M) N := by
  have hnz {P : Sq I} (hp : P.det ≠ 0) : P ≠ 0 := by
    intro e; simp [e] at hp
  have hp : 0 < ratio A M := div_pos (normSq_pos.mpr hm) (fee_pos h (hnz hm))
  have hh := hmax (M*N) (hnz (by rw [det_mul]; exact mul_ne_zero hm hn))
  rw [ratio,fee_mul h hm,det_mul,map_mul,← div_mul_div_comm] at hh
  have hr : ratio (transform A M) N ≤ 1 :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact hh) hp
  simpa using (div_le_iff₀ (fee_pos (transform_pos h hm) (hnz hn))).mp hr
