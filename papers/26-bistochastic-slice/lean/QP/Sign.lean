module
public import QP.Witness

@[expose] public section
noncomputable section
namespace QP
open Finset Equiv Matrix
open scoped ComplexOrder

def bistochastic {n : ℕ} (H : Sq n →ₗ[ℂ] Sq n) : Prop :=
  (∀ X : Sq n, X.PosSemidef → (H X).PosSemidef) ∧ H 1 = 1 ∧ ∀ X, (H X).trace = X.trace

end QP
