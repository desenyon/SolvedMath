module
public import Z.Fiber
public import Z.Valuation
public import Z.Rank

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset Equiv
variable {n m : ℕ}

def rational {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℤ) : Mat I :=
  (Int.castRingHom ℚ).mapMatrix B

theorem even_per {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℤ)
    (hb : (rational B).rank < Fintype.card I) : (2 : ℤ) ∣ B.permanent := by
  have hd : B.det = 0 := by
    by_contra h
    have hu : IsUnit (rational B) := by
      rw [isUnit_iff_isUnit_det,rational,← RingHom.map_det,isUnit_iff_ne_zero]
      simpa
    exact hb.ne (rank_of_isUnit _ hu)
  have he : (2:ℤ) ∣ B.permanent - B.det := by
    rw [permanent,det_apply',← sum_sub_distrib]
    apply Finset.dvd_sum
    intro σ _
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e
    · simp [e]
    · rw [e]
      simp only [Units.val_neg,Units.val_one,Int.cast_id,neg_mul,one_mul,sub_neg_eq_add,
        ← two_mul]
      exact dvd_mul_right _ _
  simpa [hd] using he

theorem minor_bound (ha : admissible n m) (B : ZSquare n)
    (h : m=0 ∨ (rational B).rank < m) (S : Finset (Fin n)) (hs : 0 < #S)
    (τ : Perm (Fin n)) :
    (2:ℤ)^(val n + 1) ∣
      ((n-#S).factorial:ℤ) * (-2)^#S * (minor S B τ).permanent := by
  have hle : #S ≤ n := by simpa using card_le_univ S
  obtain ⟨hv,hw⟩ := ha #S hs hle
  by_cases ht : m=0 ∨ #S<m
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (hw ht)).trans (fact_dvd _ _)) _
  have hb : (rational (minor S B τ)).rank < Fintype.card S := by
    rw [Fintype.card_coe]
    have he : (rational (minor S B τ)).rank ≤ (rational B).rank :=
      rank_submatrix_le (rational B) (fun i : S => τ i) (fun i : S => i.val)
    omega
  rw [pow_succ]
  exact mul_dvd_mul ((pow_dvd_pow _ hv).trans (fact_dvd _ _)) (even_per _ hb)

theorem level_bound (ha : admissible n m) (B : ZSquare n)
    (h : m=0 ∨ (rational B).rank < m) (S : Finset (Fin n)) (hs : 0 < #S) :
    (2:ℤ)^(val n + 1) ∣ ∑ σ : Perm (Fin n), ∏ i ∈ S, (-2 * B (σ i) i) := by
  let g : Perm (Fin n) → Finset (Fin n) := fun σ => S.image σ
  rw [← sum_fiberwise_of_maps_to (fun σ _ => mem_image_of_mem g (mem_univ σ))]
  apply Finset.dvd_sum
  intro T hT
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hT
  simp only [prod_mul_distrib,prod_const,← mul_sum]
  unfold g
  rw [slice_sum, ← mul_assoc,mul_comm ((-2:ℤ)^#S)]
  exact minor_bound ha B h S hs τ

theorem obstruction (ha : admissible n m) (B : ZSquare n)
    (h : m=0 ∨ (rational B).rank < m) :
    (encode (rational B)).permanent ≠ 0 := by
  let z : ℤ := ∑ σ : Perm (Fin n), ∏ i, (1 + -2 * B (σ i) i)
  have he : (z : ℚ) = (encode (rational B)).permanent := by
    simp [z,permanent,encode,rational,RingHom.mapMatrix_apply,sub_eq_add_neg]
  have hd : (2:ℤ)^(val n+1) ∣ z - n.factorial := by
    unfold z
    simp_rw [prod_one_add]
    rw [sum_comm, ← sum_erase_add _ _ (show ∅ ∈ (univ : Finset (Fin n)).powerset by simp)]
    simp only [prod_empty, sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,mul_one,add_sub_cancel_right]
    refine Finset.dvd_sum fun S hS => level_bound ha B h S ?_
    exact card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
  intro hz
  rw [hz] at he
  have hz' : z = 0 := by exact_mod_cast he
  rw [hz',zero_sub,dvd_neg] at hd
  apply pow_succ_padicValNat_not_dvd (p:=2) (Nat.factorial_ne_zero n)
  exact_mod_cast hd
