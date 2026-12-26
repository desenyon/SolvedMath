module
public import QP.Sign
public import QP.Coefficient
@[expose] public section
noncomputable section
namespace QP
open Matrix Finset Equiv
open scoped ComplexOrder

variable {n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

theorem preserves_sum (h : bistochastic H) (A : Sq n) : (H (A + Aᴴ)).IsHermitian := by
  have e : A + Aᴴ = (A+1) * (A+1)ᴴ - A * Aᴴ - 1 := by
    simp only [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [e,map_sub,map_sub]
  exact (((h.1 _ (posSemidef_self_mul_conjTranspose _)).isHermitian).sub
    (h.1 _ (posSemidef_self_mul_conjTranspose _)).isHermitian).sub
    (h.1 _ PosSemidef.one).isHermitian

theorem preserves_star (h : bistochastic H) (A : Sq n) : (H A)ᴴ = H Aᴴ := by
  have e := (preserves_sum h A).eq
  have f := (preserves_sum h (Complex.I • A)).eq
  rw [map_add,conjTranspose_add] at e
  simp only [map_add,conjTranspose_add,conjTranspose_smul,map_smul,
    Complex.star_def,Complex.conj_I,map_neg] at f
  ext i j
  have u := congrArg (fun M : Sq n => M i j) e
  have v := congrArg (fun M : Sq n => M i j) f
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at u v
  linear_combination (1/2:ℂ)*u + (Complex.I/2)*v +
    (((H A)ᴴ i j - (H Aᴴ)ᴴ i j + (H A) i j - (H Aᴴ) i j)/2)*Complex.I_mul_I

theorem conjugate_entry (h : bistochastic H) (a b i j : Fin n) :
    star (coeff H a b i j) = coeff H b a j i := by
  change ((H (single a b 1))ᴴ) j i = _
  rw [preserves_star h,conjTranspose_single,star_one]; rfl

theorem gamma_real (h : bistochastic H) : star (gamma (coeff H)) = gamma (coeff H) := by
  unfold gamma
  simp only [star_sum,star_mul,star_prod,conjugate_entry h]
  refine Fintype.sum_equiv (Equiv.inv (P n)) _ _ ?_
  intro σ
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ ?_
  intro τ
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ ?_
  intro ρ
  conv_rhs =>
    rhs; rw [←Equiv.prod_comp σ]
  have e : sgn σ * sgn σ = 1 := sign_sq σ
  simp only [Equiv.inv_apply,Equiv.coe_mulRight,Perm.mul_apply,show ∀ i, σ⁻¹ (σ i) = i from σ.symm_apply_apply]
  have em (v : P n) : sgn (v * σ⁻¹) = sgn v * sgn σ := by simp [sgn]
  have ei : sgn σ⁻¹ = sgn σ := by simp [sgn]
  have es (v : P n) : star (sgn v) = sgn v := by simp [sgn]
  rw [em,em,ei,es,es,es]
  generalize (∏ i, coeff H (σ i) i (τ i) (ρ i)) = z
  linear_combination -z * sgn σ * sgn τ * sgn ρ * e

theorem phi_real (h : bistochastic H) : (phi H).im = 0 := by
  rw [←Complex.conj_eq_iff_im,←Complex.star_def,phi_gamma,star_div₀,gamma_real h,star_natCast]
end QP
