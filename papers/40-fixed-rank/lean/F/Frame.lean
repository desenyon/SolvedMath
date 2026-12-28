module
public import F.Bound

@[expose] public section
noncomputable section
namespace Fixed
open Real Matrix Finset Ratios
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Mat ι}

theorem frame [Nonempty ι] (hp : Normalized P) {p : ℕ} (hr : P.rank ≤ p+2) :
    ∃ (w : ι → ℝ) (z : ι → Option (Fin p) → ℝ), ∀ i j,
      P i j = w i*w j - ∑ k, z i k*z j k := by
  classical
  obtain ⟨_,hd,h,hu⟩ := hp
  let U : Mat ι := h.eigenvectorUnitary
  have e : P = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.spectral_theorem
  let term := fun i j k => U i k * h.eigenvalues k * U j k
  have he (i j : ι) : P i j = ∑ k, term i j k := by
    conv_lhs => rw [e,mul_apply]
    simp only [mul_diagonal,transpose_apply,term]
  obtain ⟨t,ht⟩ : ∃ t, 0 < h.eigenvalues t := by
    by_contra! hn
    let i := Classical.arbitrary ι
    have hv : P i i ≤ 0 := by
      rw [he]
      exact sum_nonpos fun k _ => by
        unfold term
        linarith only [mul_nonpos_of_nonpos_of_nonneg (hn k) (sq_nonneg (U i k))]
    linarith [hd i]
  let s := univ.filter fun k => h.eigenvalues k ≠ 0
  have hc : #s = P.rank := by rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have hm : t ∈ s := mem_filter.mpr ⟨mem_univ _,ht.ne'⟩
  let S := s.erase t
  have hl : Fintype.card S ≤ Fintype.card (Option (Fin p)) := by
    rw [Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
    have hx : #S+1 = #s := card_erase_add_one hm
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hl
  let w := fun i => U i t * √(h.eigenvalues t)
  let x := fun i (k : S) => U i k * √(-h.eigenvalues k)
  let z := fun i => Function.extend g (x i) (fun _ => 0)
  refine ⟨w,z,fun i j => ?_⟩
  have hz : ∑ k, x i k*x j k = ∑ l, z i l*z j l :=
    Fintype.sum_of_injective g g.injective _ _
      (fun l hl => by simp [z,Function.extend_apply' _ _ _ hl])
      (fun k => by simp [z,g.injective.extend_apply])
  have hs : ∑ k ∈ S, term i j k = -∑ k, x i k*x j k := by
    rw [sum_subtype S (p := fun k => k ∈ S) (fun _ => Iff.rfl),← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hn : h.eigenvalues k ≤ 0 :=
      le_of_not_gt fun h' => (mem_erase.mp k.property).1 (hu _ t h' ht)
    dsimp [x,term]
    linarith only [congrArg (fun r => U i k * U j k * r) (sq_sqrt (neg_nonneg.mpr hn))]
  have hh : ∑ k ∈ s, term i j k = ∑ k, term i j k := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    have h0 : h.eigenvalues k = 0 := by simpa [s] using hk
    simp [term,h0]
  rw [he,← hh,← add_sum_erase _ _ hm,hs,← hz]
  have ht' : term i j t = w i*w j := by
    unfold term w
    linarith only [congrArg (fun r => U i t * U j t * r) (sq_sqrt ht.le)]
  rw [ht',sub_eq_add_neg]

theorem halfspace [Nonempty ι] (hp : Normalized P) {p : ℕ} (hr : P.rank ≤ p+2) :
    ∃ (y : ι → ℝ) (x : ι → Fin p → ℝ), (∀ i, 0 < y i) ∧
      ∀ i j, y i^2 + y j^2 + sqdist x i j = 2*P i j*y i*y j := by
  obtain ⟨w,z,h⟩ := frame hp hr
  let b := fun i => w i + z i none
  let c := fun i => w i - z i none
  let u := fun i (k : Fin p) => z i (some k)
  have hr (i j : ι) : 2*P i j = b i*c j + c i*b j - 2*(∑ k, u i k*u j k) := by
    rw [h,Fintype.sum_option]; dsimp [b,c,u]; ring
  have hd (i : ι) : b i*c i = 1 + ∑ k, u i k*u i k := by linarith [hr i i,hp.2.1 i]
  have hn (i : ι) : b i ≠ 0 := by
    intro h0
    have hl : 0 ≤ ∑ k, u i k*u i k := sum_nonneg fun k _ => mul_self_nonneg _
    have he := hd i
    rw [h0,zero_mul] at he
    linarith
  let y := fun i => |b i|⁻¹
  let x := fun i k => u i k / b i
  refine ⟨y,x,fun i => inv_pos.mpr (abs_pos.mpr (hn i)),fun i j => ?_⟩
  have hii := hn i
  have hjj := hn j
  have he : sqdist x i j = (∑ k, u i k*u i k) / (b i)^2 +
      (∑ k, u j k*u j k) / (b j)^2 - 2*(∑ k, u i k*u j k)/(b i*b j) := by
    simp only [sqdist,x,mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro k _
    field_simp; ring
  have ht : y i^2+y j^2+sqdist x i j = 2*P i j/(b i*b j) := by
    rw [he,hr,← sub_eq_iff_eq_add'.mpr (hd i),← sub_eq_iff_eq_add'.mpr (hd j)]
    unfold y
    rw [inv_pow,inv_pow,sq_abs,sq_abs]
    field_simp; ring
  have hm : 0 < b i*b j := by
    by_contra! hn'
    have h1 : 0 < y i := inv_pos.mpr (abs_pos.mpr hii)
    have h2 : 0 ≤ sqdist x i j := by unfold sqdist; positivity
    have h3 := div_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num : (0:ℝ)<2) (hp.1 i j)).le hn'
    nlinarith [sq_pos_of_pos h1]
  rw [ht]
  unfold y
  rw [mul_assoc (2*P i j),← mul_inv,← abs_mul, abs_of_pos hm, div_eq_mul_inv]
