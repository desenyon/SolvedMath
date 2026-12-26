module
public import QP.Witness

@[expose] public section
noncomputable section
namespace QP
open Finset Equiv Matrix
open scoped ComplexOrder

def bistochastic {n : ℕ} (H : Sq n →ₗ[ℂ] Sq n) : Prop :=
  (∀ X : Sq n, X.PosSemidef → (H X).PosSemidef) ∧ H 1 = 1 ∧ ∀ X, (H X).trace = X.trace

theorem witness_bistochastic : bistochastic witness :=
  ⟨fun _ h => witness_pos h,witness_unital,witness_trace⟩

theorem scale_term (σ ρ τ : P 6) :
    ∏ a, coeff witness a (σ a) (ρ a) (τ a) =
    ((8:ℂ)⁻¹ ^ 6 * 2) * ∏ a, coeff raw a (σ a) (ρ a) (τ a) := by
  simp only [witness_entries,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Equiv.prod_comp ρ diagD,Equiv.prod_comp τ (fun j => star (diagD j)),←prod_mul_distrib]
  simp only [d_weight]
  norm_num [Fin.prod_univ_succ,wt]

theorem witness_gamma : gamma (coeff witness) = -(1/128:ℂ) := by
  have h : gamma (coeff witness) = ((8:ℂ)⁻¹ ^ 6 * 2) * gamma (coeff raw) := by
    simp only [gamma,mul_sum,scale_term]
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro ρ _
    apply sum_congr rfl
    intro τ _
    ring
  rw [h,raw_gamma]
  norm_num

theorem six : ∃ H : Sq 6 →ₗ[ℂ] Sq 6, bistochastic H ∧ phi H = -(1/92160:ℂ) ∧ phi H < 0 := by
  refine ⟨witness,witness_bistochastic,?_⟩
  rw [phi_gamma,witness_gamma]
  norm_num [Nat.factorial]

end QP
