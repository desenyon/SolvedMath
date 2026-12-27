module
public import M.Tensors

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset Complex Sum
open scoped ComplexConjugate
variable {I J K D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype D] [Nonempty D]

omit [Fintype D] [Nonempty D] in
theorem block_inv (F : (I → D) → ℂ) (G : (J → D) → ℂ)
    (γ : Perm I × Perm J) (x : I ⊕ J → D) :
    project blocks (separate F G) (x ∘ blocks γ) = project blocks (separate F G) x := by
  rw [factor_project]
  exact congrArg₂ (· * ·) (full_invariant F γ.1 (x ∘ inl)) (full_invariant G γ.2 (x ∘ inr))

theorem separated_sum (F : (I → D) → ℂ) (G : (J → D) → ℂ) :
    (symmSum F * symmSum G).re ≤ (symmSum (separate F G)).re := by
  unfold symmSum
  rw [←factor_pairing,←factor_project]
  apply restricted blocks blocks_inj _ (block_inv F G)
  intro σ
  obtain ⟨τ,γ,h,he⟩ := block_factor σ
  have e (x : I ⊕ J → D) : project blocks (separate F G) (x ∘ σ) =
      project blocks (separate F G) (x ∘ τ) := by
    have eq : x ∘ σ = (x ∘ τ) ∘ blocks γ := by
      funext i
      exact congrArg x (he i)
    rw [eq,block_inv]
  simp only [e]
  rw [factor_project]
  exact cross_pos _ _ h

theorem lieb_sum (V : I ⊕ J → D → ℂ) :
    ((gram (V ∘ inl)).permanent * (gram (V ∘ inr)).permanent).re ≤
      (gram V).permanent.re := by
  rw [gram_sum,gram_sum,gram_sum,split_word]
  exact separated_sum _ _

theorem relabel {R : Type} [CommSemiring R] (A : Matrix K K R) (f : I ≃ K) :
    (A.submatrix f f).permanent = A.permanent := by
  apply Fintype.sum_equiv (Equiv.permCongr f)
  intro σ
  apply Fintype.prod_equiv f
  intro i
  simp [Equiv.permCongr_apply]

omit [Nonempty D] in
theorem gram_relabel (V : K → D → ℂ) (e : I ≃ K) :
    (gram (V ∘ e)).permanent = (gram V).permanent := relabel (gram V) e

theorem lieb (V : K → D → ℂ) (e : I ⊕ J ≃ K) :
    (gram (V ∘ e ∘ inl)).permanent.re * (gram (V ∘ e ∘ inr)).permanent.re ≤
      (gram V).permanent.re := by
  have h := lieb_sum (V ∘ e)
  rw [gram_relabel V e,mul_re,(gram_real _).1,zero_mul,sub_zero] at h
  exact h

end Modulus
