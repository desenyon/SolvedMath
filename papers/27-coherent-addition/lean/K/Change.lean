module
public import K.Axis

@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
variable {n m : ℕ}

theorem expand (H : Sq n →ₗ[ℂ] Sq n) (X : Sq n) (i j : Fin n) :
    H X i j = ∑ b, ∑ a, X a b * coeff H a b i j := by
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [sum_comm]
  simp only [map_sum,Matrix.sum_apply]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [show single a b (X a b) = X a b • single a b (1:ℂ) by simp,map_smul]
  rfl

theorem gm_in (M : Sq n) (H : Sq n →ₗ[ℂ] Sq n) :
    gamma (coeff (H.comp (sand M))) = M.det * star M.det * gamma (coeff H) := by
  let T : Tensor ℂ n := fun a b i j => coeff H i j a b
  have e : (fun a b i j => coeff (H.comp (sand M)) i j a b) =
      fourth Mᴴ (fun a b i j => ∑ u, Mᵀ i u * T a b u j) := by
    funext a b i j
    change H (M * single i j 1 * Mᴴ) a b = _
    rw [expand]
    simp only [fourth,transpose_apply,sand_single,conjTranspose_apply,T,mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    ring
  rw [← gm_trans,e,gm_fourth,gm_third,det_transpose,det_conjTranspose,show gamma T = _ from gm_trans (coeff H)]
  ring

def compMap (H : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) : Sq m →ₗ[ℂ] Sq m :=
  (sand U).comp (H.comp (sand Vᴴ))

theorem gm_comp (H : Sq n →ₗ[ℂ] Sq n) (U V : Sq n) :
    gamma (coeff (compMap H U V)) =
      U.det * star U.det * (star V.det * V.det * gamma (coeff H)) := by
  rw [compMap,gm_out,gm_in,det_conjTranspose,star_star]

end Slice
