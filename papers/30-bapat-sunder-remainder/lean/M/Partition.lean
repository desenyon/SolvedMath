module
public import M.Cut
@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Sum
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

theorem block_factor (σ : Perm (I ⊕ J)) :
    ∃ (τ : Perm (I ⊕ J)) (γ : Perm I × Perm J), Cross τ ∧
      ∀ i, σ i = τ (sumCongr γ.1 γ.2 i) := by
  obtain ⟨τ,h,hc⟩ := cut σ
  obtain ⟨γ,g⟩ := split_perm (σ:=τ*σ) hc
  refine ⟨τ,γ,h,?_⟩
  intro i
  rw [←g,Perm.mul_apply,h.twice]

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

end Modulus
