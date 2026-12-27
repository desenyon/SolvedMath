module
public import M.Tensors

@[expose] public section
noncomputable section
namespace Modulus
variable {𝕜 : Type} [RCLike 𝕜]
open Matrix Equiv Finset RCLike Sum
open scoped ComplexConjugate
variable {I J K D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype D] [Nonempty D]

omit [Fintype D] [Nonempty D] in
theorem block_inv (F : (I → D) → 𝕜) (G : (J → D) → 𝕜)
    (γ : Perm I × Perm J) (x : I ⊕ J → D) :
    project blocks (separate F G) (x ∘ blocks γ) = project blocks (separate F G) x := by
  rw [factor_project]
  exact congrArg₂ (· * ·) (full_invariant F γ.1 (x ∘ inl)) (full_invariant G γ.2 (x ∘ inr))

end Modulus
