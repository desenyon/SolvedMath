module
public import K.Tensor

@[expose] public section
noncomputable section
namespace Orbit
open Finset Equiv Sum Matrix
open scoped ComplexOrder Kronecker
variable {I J : Type} [Fintype I] [Fintype J]
theorem split_perm {σ : Perm (I ⊕ J)} (h : ∀ i, (σ i).isLeft = i.isLeft) :
    ∃ γ : Perm I × Perm J, σ = sumCongr γ.1 γ.2 := by
  have l (i : I) : ∃ a, σ (inl i) = inl a := isLeft_iff.mp (h _)
  have r (j : J) : ∃ b, σ (inr j) = inr b := by
    have e := h (inr j)
    cases t : σ (inr j) with
    | inl i => simp [t] at e
    | inr b => exact ⟨b,rfl⟩
  choose a ha using l
  choose b hb using r
  have ia : Function.Injective a := by
    intro i j e
    exact inl.inj (σ.injective (by rw [ha,ha,e]))
  have ib : Function.Injective b := by
    intro i j e
    exact inr.inj (σ.injective (by rw [hb,hb,e]))
  refine ⟨(ofBijective a (Finite.injective_iff_bijective.mp ia),
    ofBijective b (Finite.injective_iff_bijective.mp ib)),?_⟩
  apply Equiv.ext
  rintro (i|j)
  · exact ha i
  · exact hb j

omit [Fintype I] [Fintype J] in
theorem blocks_inj : Function.Injective
    (fun γ : Perm I × Perm J => sumCongr γ.1 γ.2) := by
  intro γ δ h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact inl.inj (DFunLike.congr_fun h (inl i))
  · apply Equiv.ext
    intro j
    exact inr.inj (DFunLike.congr_fun h (inr j))

def ds (P : Matrix I I ℂ) (Q : Matrix J J ℂ) := fromBlocks P 0 0 Q

theorem ds_psd {P : Matrix I I ℂ} {Q : Matrix J J ℂ} (p : P.PosSemidef) (q : Q.PosSemidef) :
    (ds P Q).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at *
  constructor
  · apply IsHermitian.ext
    rintro (i|i) (j|j)
    · exact p.1.apply _ _
    · exact star_zero _
    · exact star_zero _
    · exact q.1.apply _ _
  · intro x
    have h := add_nonneg (p.2 (x ∘ Sum.inl)) (q.2 (x ∘ Sum.inr))
    simpa [ds,dotProduct,mulVec,Fintype.sum_sum_type] using h

variable [DecidableEq I] [DecidableEq J]

theorem ds_per (P : Matrix I I ℂ) (Q : Matrix J J ℂ) :
    (ds P Q).permanent = P.permanent * Q.permanent := by
  symm
  rw [permanent,permanent,permanent,sum_mul]
  simp only [mul_sum]
  rw [←Fintype.sum_prod_type' (fun (i : Perm I) (j : Perm J) => (∏ k, P (i k) k) * (∏ k,Q (j k) k))]
  apply Fintype.sum_of_injective _ blocks_inj
  · intro σ hs
    have h : ¬∀ i, (σ i).isLeft = i.isLeft := by
      intro hc
      obtain ⟨γ,rfl⟩ := split_perm hc
      exact hs ⟨γ,rfl⟩
    obtain ⟨x,hx⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ x)
    cases x <;> cases e : σ _ <;> simp_all [ds]
  · intro w
    rw [Fintype.prod_sum_type]; rfl

variable {L : Type} [Fintype L] [DecidableEq L]
theorem kron_ds (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (R : Matrix L L ℂ) :
    (P ⊗ₖ ds Q R).permanent = (P ⊗ₖ Q).permanent * (P ⊗ₖ R).permanent := by
  rw [←ds_per]
  apply reindex (prodSumDistrib I J L)
  rintro ⟨i,a|a⟩ ⟨j,b|b⟩ <;> simp [ds,kroneckerMap_apply]

theorem switch (P : Matrix I I ℂ) (Q : Matrix J J ℂ) :
    (P ⊗ₖ Q).permanent = (Q ⊗ₖ P).permanent := by
  apply reindex (Equiv.prodComm I J)
  intro i j
  simp [kroneckerMap_apply,mul_comm]

theorem ds_kron (P : Matrix I I ℂ) (Q : Matrix J J ℂ) (R : Matrix L L ℂ) :
    (ds P Q ⊗ₖ R).permanent = (P ⊗ₖ R).permanent * (Q ⊗ₖ R).permanent := by
  rw [switch,kron_ds,switch R P,switch R Q]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem dsT (P : Matrix I I ℂ) (Q : Matrix J J ℂ) : (ds P Q)ᵀ = ds Pᵀ Qᵀ := by
  simp [ds,fromBlocks_transpose]

theorem twist (P : Matrix I I ℂ) (Q : Matrix J J ℂ) :
    (Pᵀ ⊗ₖ Q).permanent = (Qᵀ ⊗ₖ P).permanent := by
  rw [switch,←permanent_transpose]
  rfl

end Orbit
