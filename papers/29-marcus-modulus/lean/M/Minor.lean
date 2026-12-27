module
public import M.Blocks
@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset Equiv Sum
variable {I J K : Type}

def insertPerm (e : I ⊕ J ≃ K) (τ : Perm I) (ρ : Perm J) : Perm K :=
  e.permCongr (sumCongr τ ρ)

theorem insert_left (e : I ⊕ J ≃ K) (τ : Perm I) (ρ : Perm J) (i : I) :
    insertPerm e τ ρ (e (inl i)) = e (inl (τ i)) := by
  rw [insertPerm,permCongr_apply,symm_apply_apply]; rfl

theorem insert_right (e : I ⊕ J ≃ K) (τ : Perm I) (ρ : Perm J) (j : J) :
    insertPerm e τ ρ (e (inr j)) = e (inr (ρ j)) := by
  rw [insertPerm,permCongr_apply,symm_apply_apply]; rfl

theorem insert_inj (e : I ⊕ J ≃ K) (τ : Perm I) : Function.Injective (insertPerm e τ) := by
  intro ρ γ eq
  apply Equiv.ext
  intro j
  have h := Equiv.congr_fun eq (e (inr j))
  rw [insert_right,insert_right] at h
  exact inr.inj (e.injective h)

variable [Fintype I] [Fintype J]

theorem inserted {e : I ⊕ J ≃ K} {τ : Perm I} {σ : Perm K}
    (h : ∀ i, σ (e (inl i)) = e (inl (τ i))) : σ ∈ Set.range (insertPerm e τ) := by
  let δ := e.permCongr.symm σ
  have left (i : I) : δ (inl i) = inl (τ i) := by
    rw [show δ = e.permCongr.symm σ from rfl,permCongr_symm_apply,h,symm_apply_apply]
  have side (x) : (δ x).isLeft = x.isLeft := by
    rcases x with i|j
    · rw [left]; rfl
    · cases h' : δ (inr j) with
      | inl i =>
        have he := left (τ.symm i)
        rw [apply_symm_apply] at he
        exact False.elim (Sum.inr_ne_inl (δ.injective (h'.trans he.symm)))
      | inr _ => rfl
  obtain ⟨⟨γ,ρ⟩,eq⟩ := split_perm side
  have hr : γ = τ := by
    apply Equiv.ext
    intro i
    exact inl.inj ((Equiv.congr_fun eq (inl i)).symm.trans (left i))
  subst γ
  exact ⟨ρ,(congrArg e.permCongr eq.symm).trans (e.permCongr.apply_symm_apply σ)⟩

variable [Fintype K] [DecidableEq K] [DecidableEq J]

theorem mass_minor (C : Matrix K K ℝ) (e : I ⊕ J ≃ K) (τ : Perm I) :
    (∑ σ : Perm K, if ∀ i, σ (e (inl i)) = e (inl (τ i)) then
      ∏ k, C k (σ k) else 0) =
    (∏ i, C (e (inl i)) (e (inl (τ i)))) *
      (C.submatrix (e ∘ inr) (e ∘ inr)).permanent := by
  rw [←permanent_transpose,permanent,mul_sum]
  symm
  apply Fintype.sum_of_injective _ (insert_inj e τ)
  · intro σ hs
    exact ite_eq_right (fun h => hs (inserted h))
  intro ρ
  rw [ite_eq_left (insert_left e τ ρ),
    ←Equiv.prod_comp e (fun k => C k (insertPerm e τ ρ k)),Fintype.prod_sum_type]
  simp only [transpose_apply,submatrix_apply,Function.comp_apply,insert_left,insert_right]

end Modulus
