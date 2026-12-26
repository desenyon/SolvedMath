module
public import K.Positive
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
variable {H : Sq 2 →ₗ[ℂ] Sq 2}

def skew : Sq 2 := !![0, -1; 1, 0]

theorem two_eval (h : Positive H) (e : coeff H 0 0 0 1 = 0) (f : coeff H 0 0 1 0 = 0) :
    gamma (coeff H) = (sliceAt H 0 * (skew * (sliceAt H 1)ᵀ * skewᴴ)).trace +
      coeff H 0 1 0 1 * star (coeff H 0 1 0 1) +
      coeff H 0 1 1 0 * star (coeff H 0 1 1 0) := by
  rw [conjugate_entry h,conjugate_entry h]
  have g (T : Tensor ℂ 1) : gamma T = T 0 0 0 0 := by
    rw [gamma_step (n:=0)]
    simp [eps,gamma_zero]
  have j (b : Fin 2) : jump b (0:Fin 1) = if b = 0 then 1 else 0 := by
    fin_cases b <;> simp [jump]
  rw [gamma_step (n:=1)]
  simp only [g,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,j]
  simp only [trace,Fin.sum_univ_two,diag_apply,Matrix.mul_apply,transpose_apply,conjTranspose_apply,sliceAt,of_apply]
  norm_num [eps,skew,e,f]
  ring

theorem two_diag (h : Positive H) (e : coeff H 0 0 0 1 = 0) (f : coeff H 0 0 1 0 = 0) :
    0 ≤ gamma (coeff H) := by
  rw [two_eval h e f]
  exact add_nonneg (add_nonneg (trace_pair (slice_pos h 0)
    ((slice_pos h 1).transpose.mul_mul_conjTranspose_same skew)) (mul_star_self_nonneg _))
    (mul_star_self_nonneg _)

theorem two (h : Positive H) : 0 ≤ gamma (coeff H) := by
  let A := H (single 0 0 1)
  have ha := (h _ (psingle 0)).isHermitian
  let U : Sq 2 := ha.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have hd : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ ha.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose]
      using ha.conjStarAlgAut_star_eigenvectorUnitary
  let G := (sand Uᴴ).comp H
  have hv : Positive G := fun X hx => (h X hx).mul_mul_conjTranspose_same Uᴴ
  have he (i j : Fin 2) (hij : i ≠ j) : coeff G 0 0 i j = 0 := by
    change (Uᴴ * A * (Uᴴ)ᴴ) i j = _
    rw [conjTranspose_conjTranspose,hd,diagonal_apply_ne _ hij]
  have t := two_diag hv (he 0 1 (by decide)) (he 1 0 (by decide))
  have hdet := congrArg Matrix.det hu
  rw [det_mul,det_one,det_conjTranspose] at hdet
  unfold G at t
  rwa [gm_out,det_conjTranspose,
    star_star,hdet,one_mul] at t

end Slice
