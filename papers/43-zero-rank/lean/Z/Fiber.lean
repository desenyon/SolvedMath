module
public import Z.Base

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Equiv Finset
abbrev ZSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
variable {n : ℕ} (S : Finset (Fin n))

abbrev Outside := {i : Fin n // i ∉ S}
abbrev Splits := Perm S × Perm (Outside S)

def paste (v : Splits S) := (Equiv.sumCompl (· ∈ S)).permCongr (sumCongr v.1 v.2)

theorem paste_in (v : Splits S) (i : S) : paste S v i = v.1 i := by
  change paste S v ((sumCompl (· ∈ S)) (Sum.inl i)) = _
  rw [paste,permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem paste_out (v : Splits S) (i : Outside S) : paste S v i = v.2 i := by
  change paste S v ((sumCompl (· ∈ S)) (Sum.inr i)) = _
  rw [paste,permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem paste_inj : Function.Injective (paste S) := by
  intro v w e
  apply Prod.ext
  · exact Equiv.ext fun i => Subtype.ext ((paste_in S v i).symm.trans
      ((DFunLike.congr_fun e i.val).trans (paste_in S w i)))
  · exact Equiv.ext fun i => Subtype.ext ((paste_out S v i).symm.trans
      ((DFunLike.congr_fun e i.val).trans (paste_out S w i)))

theorem paste_onto (ρ : Perm (Fin n)) (h : ∀ i, ρ i ∈ S ↔ i ∈ S) :
    ∃ v, paste S v = ρ := by
  let v : Splits S := ⟨ρ.subtypePerm h, ρ.subtypePerm (fun i => not_congr (h i))⟩
  refine ⟨v,Equiv.ext fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact paste_in S v ⟨i,hi⟩
  · exact paste_out S v ⟨i,hi⟩

def minor (B : ZSquare n) (τ : Perm (Fin n)) :=
  B.submatrix (fun i : S => τ i) (fun j : S => j.val)

theorem slice_sum (B : ZSquare n) (τ : Perm (Fin n)) :
    (∑ σ : Perm (Fin n) with S.image (fun i => σ i) = S.image τ, ∏ i ∈ S, B (σ i) i) =
      ((n-#S).factorial : ℤ) * (minor S B τ).permanent := by
  have he : Fintype.card (Outside S) = n-#S := by
    unfold Outside
    rw [Fintype.card_subtype_compl, Fintype.card_fin,Fintype.card_coe]
  have eq : (∑ v : Splits S, ∏ i : S, minor S B τ (v.1 i) i) =
      ((n-#S).factorial : ℤ) * (minor S B τ).permanent := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_perm,he,nsmul_eq_mul,permanent,mul_sum]
  rw [← eq]
  symm
  apply sum_bij (fun v _ => τ * paste S v)
  · intro v _
    simp only [mem_filter,mem_univ,true_and]
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨v.1 ⟨i,hi⟩,(v.1 ⟨i,hi⟩).property,?_⟩
      exact congrArg τ (paste_in S v ⟨i,hi⟩).symm
    · rw [card_image_of_injective _ τ.injective,card_image_of_injective _ (τ * paste S v).injective]
  · exact fun _ _ _ _ e => paste_inj S (mul_left_cancel e)
  · intro σ hσ
    have g := (mem_filter.mp hσ).2
    have h (i : Fin n) : (τ⁻¹*σ) i ∈ S ↔ i ∈ S := by
      have e : σ i ∈ S.image τ ↔ σ i ∈ S.image σ := by rw [g]
      have hi : σ i ∈ S.image σ ↔ i ∈ S := by simp [mem_image]
      rw [hi] at e
      rw [← e,Perm.mul_apply]
      constructor
      · exact fun hi => mem_image.mpr ⟨_,hi,by simp⟩
      · rintro hh
        obtain ⟨j,hj,hji⟩ := mem_image.mp hh
        simpa [← hji] using hj
    obtain ⟨v,hv⟩ := paste_onto S _ h
    exact ⟨v,mem_univ _,by rw [hv,mul_inv_cancel_left]⟩
  · intro v _
    rw [← prod_coe_sort S]
    exact prod_congr rfl fun i _ => congrArg (fun j => B (τ j) i) (paste_in S v i).symm
