module
public import QP.Sign

@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
variable {n : ℕ}

theorem gm_four (T : Tensor ℂ n) :
    (n.factorial:ℂ) * gamma T =
    ∑ α : P n, ∑ β : P n, ∑ δ : P n, ∑ ζ : P n,
      sgn α * sgn β * sgn δ * sgn ζ * ∏ a, T (α a) (β a) (δ a) (ζ a) := by
  have h : (n.factorial:ℂ) * gamma T = ∑ _ : P n, gamma T := by
    simp [P,Fintype.card_perm]
  rw [h]
  apply sum_congr rfl
  intro α _
  unfold gamma
  refine Fintype.sum_equiv (Equiv.mulRight α) _ _ ?_
  intro β
  refine Fintype.sum_equiv (Equiv.mulRight α) _ _ ?_
  intro δ
  refine Fintype.sum_equiv (Equiv.mulRight α) _ _ ?_
  intro ζ
  have sq : sgn α * sgn α = 1 := by
    have e : sgn α⁻¹ = sgn α := by simp [sgn]
    conv => lhs; lhs; rw [← e]
    simp [sgn, ← Int.cast_mul, ← Units.val_mul]
  have ms (π : P n) : sgn (π * α) = sgn π * sgn α := by simp [sgn]
  simp only [Equiv.coe_mulRight,ms,Perm.mul_apply]
  rw [←Equiv.prod_comp α (fun i => T i (β i) (δ i) (ζ i))]
  congr 1
  calc
    _ = sgn β * sgn δ * sgn ζ * (sgn α * sgn α) * (sgn α * sgn α) := by rw [sq]; ring
    _ = _ := by ring

theorem gm_trans (T : Tensor ℂ n) :
    gamma (fun a b i j => T i j a b) = gamma T := by
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  rw [gm_four,gm_four]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext β; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro δ _
  conv_lhs =>
    arg 2; ext β; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro ζ _
  rw [sum_comm]
  apply sum_congr rfl
  intro α _
  apply sum_congr rfl
  intro β _
  ring

theorem gm_swap (T : Tensor ℂ n) :
    gamma (fun a b i j => T a b j i) = gamma T := by
  unfold gamma
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro τ _
  ring

def fourth (M : Sq n) (T : Tensor ℂ n) : Tensor ℂ n :=
  fun a b i j => ∑ u, M j u * T a b i u

theorem gm_fourth (M : Sq n) (T : Tensor ℂ n) :
    gamma (fourth M T) = M.det * gamma T := by
  unfold gamma
  simp only [mul_sum]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro ρ _
  let R : Sq n := of fun j a => T a (σ a) (ρ a) j
  have e := congrArg (sgn σ * sgn ρ * ·) (det_mul M R)
  rw [mul_left_comm (sgn σ * sgn ρ) M.det] at e
  simp only [det_apply',of_apply,mul_sum,R,mul_apply] at e
  simpa only [fourth,sgn,mul_assoc,det_apply'] using e

theorem gm_third (M : Sq n) (T : Tensor ℂ n) :
    gamma (fun a b i j => ∑ u, M i u * T a b u j) = M.det * gamma T := by
  rw [← gm_swap,← gm_swap T]
  exact gm_fourth M _

theorem gm_out (M : Sq n) (H : Sq n →ₗ[ℂ] Sq n) :
    gamma (coeff ((sand M).comp H)) = M.det * star M.det * gamma (coeff H) := by
  have e : coeff ((sand M).comp H) =
      fourth Mᴴᵀ (fun a b i j => ∑ u, M i u * coeff H a b u j) := by
    funext a b i j
    change (M * _ * Mᴴ) i j = _
    simp only [fourth,transpose_apply,mul_apply,coeff]
    apply sum_congr rfl
    intro u _
    ring
  rw [e,gm_fourth,gm_third,det_transpose,det_conjTranspose]
  ring

end Slice
