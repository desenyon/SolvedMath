module
public import QP.Gamma
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section
noncomputable section
namespace QP
open Matrix Equiv Equiv.Perm Finset MvPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

def signR (σ : Perm I) : ℂ := (sign σ : ℤ)
def disc (A : I → Matrix I I ℂ) : ℂ :=
  ∑ τ : Perm I, signR τ * ∑ σ : Perm I, signR σ * ∏ i, A i (σ i) (τ i)

def ones (I : Type*) [Fintype I] [DecidableEq I] : I →₀ ℕ :=
  ∑ i, Finsupp.single i 1

def pencil (A : I → Matrix I I ℂ) : Matrix I I (MvPolynomial I ℂ) :=
  Matrix.of fun i j => ∑ k, C (A k i j) * X k

def polynomialD (A : I → Matrix I I ℂ) : ℂ := ((pencil A).det).coeff (ones I)

theorem pick_term (f : I → I) (c : I → ℂ) :
    (∏ i, C (c i) * X (f i)).coeff (ones I) =
      if (∑ i, Finsupp.single (f i) (1:ℕ)) = ones I then ∏ i, c i else 0 := by
  rw [Finset.prod_mul_distrib,← map_prod,coeff_C_mul]
  simp only [X,← monomial_sum_one,coeff_monomial]
  split <;> simp

theorem onto_of_ones (f : I → I) (h : (∑ i, Finsupp.single (f i) (1:ℕ)) = ones I) :
    Function.Surjective f := by
  intro y
  by_contra! hn
  have he := DFunLike.congr_fun h y
  simp [ones,Finsupp.finsetSum_apply,Finsupp.single_apply,hn] at he

theorem linear_product (c : I → I → ℂ) :
    (∏ j, ∑ k, C (c j k) * X k).coeff (ones I) =
      ∑ τ : Perm I, ∏ j, c j (τ.symm j) := by
  rw [Fintype.prod_sum (κ := fun _ => I) (fun j k => C (c j k) * X k),coeff_sum]
  symm
  apply Fintype.sum_of_injective (fun τ : Perm I => (τ.symm : I → I))
  · intro τ σ h
    exact Equiv.symm_bijective.injective (Equiv.ext fun i => congrFun h i)
  · intro f hf
    rw [pick_term f (fun j => c j (f j)),ite_eq_right]
    intro e
    have h := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨onto_of_ones f e,rfl⟩
    exact hf ⟨(Equiv.ofBijective f h).symm,rfl⟩
  intro τ
  rw [pick_term τ.symm (fun j => c j (τ.symm j)),ite_eq_left]
  exact Equiv.sum_comp τ.symm (fun j => Finsupp.single j (1:ℕ))

theorem sign_sq (τ : Perm I) : signR τ * signR τ = 1 := by
  have e : sign τ * sign τ = 1 := by
    calc
      _ = sign τ * sign τ⁻¹ := by rw [sign_inv]
      _ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  unfold signR
  rw [← Int.cast_mul,← Units.val_mul,e]; norm_num

theorem polynomialD_eq (A : I → Matrix I I ℂ) : polynomialD A = disc A := by
  rw [polynomialD,det_apply',coeff_sum]
  have ht (σ : Perm I) :
      ((↑↑(sign σ) : MvPolynomial I ℂ) * ∏ j, pencil A (σ j) j).coeff (ones I) =
        signR σ * ∑ τ : Perm I, ∏ j, A (τ.symm j) (σ j) j := by
    rw [show (↑↑(sign σ) : MvPolynomial I ℂ) = C (signR σ) by simp [signR],
      coeff_C_mul]
    exact congrArg (signR σ * ·) (linear_product fun j k => A k (σ j) j)
  simp_rw [ht,Finset.mul_sum]
  rw [Finset.sum_comm,disc]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  have hs : signR (σ * τ) = signR σ * signR τ := by simp [signR]
  rw [← Equiv.prod_comp τ (fun j => A (τ.symm j) (σ j) j)]
  change _ = signR τ * (signR (σ * τ) * ∏ i, A i ((σ * τ) i) (τ i))
  simp only [hs,Perm.mul_apply,Equiv.symm_apply_apply]
  rw [← mul_assoc,← mul_assoc,mul_comm (signR τ) (signR σ),mul_assoc (signR σ) (signR τ),
    sign_sq,mul_one]

theorem normalized_mixed {n : ℕ} (A : Fin n → Sq n) :
    mixed A = ((pencil A).det).coeff (ones (Fin n)) / n.factorial := by
  change mixed A = polynomialD A / _
  rw [polynomialD_eq, mixed, disc, Finset.sum_comm]
  simp only [Finset.mul_sum,sgn,signR,←mul_assoc]
  congr 1
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  ring

end QP
