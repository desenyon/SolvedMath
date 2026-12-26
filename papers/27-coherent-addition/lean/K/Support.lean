module
public import K.Change
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
variable {m n : ℕ}

theorem gm_det (T : Tensor ℂ n) :
    gamma T = ∑ σ : P n, ∑ τ : P n, sgn σ * sgn τ *
      (Matrix.of fun i a => T a (σ a) i (τ a)).det := by
  rw [←gm_swap]
  simp only [gamma,det_apply',Matrix.of_apply,mul_sum,sgn,mul_assoc]

theorem small (U : Rect m n) (W : Rect n m) (h : U.rank < m) :
    (U * W).det = 0 := by
  by_contra hn
  have hi := rank_of_isUnit (U*W) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hh := rank_mul_le_left U W
  rw [hi,Fintype.card_fin] at hh
  exact h.not_ge hh

theorem gm_vanish (H : Sq m →ₗ[ℂ] Sq n) (U : Rect m n) (h : U.rank < m) :
    gamma (coeff ((sand U).comp H)) = 0 := by
  rw [gm_det]
  refine sum_eq_zero fun σ _ => sum_eq_zero fun τ _ => ?_
  let W : Rect n m := of fun i a => (H (single a (σ a) 1) * Uᴴ) i (τ a)
  have e : (Matrix.of fun i a => coeff ((sand U).comp H) a (σ a) i (τ a)) = U * W := by
    ext i a
    change (U * H (single a (σ a) 1) * Uᴴ) i (τ a) = _
    rw [Matrix.mul_assoc]
    simp only [W,Matrix.mul_apply,of_apply]
  rw [e,small U W h,mul_zero]

theorem gm_excess (H : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) (h : n < m) :
    gamma (coeff (compMap H U V)) = 0 := by
  apply gm_vanish
  exact lt_of_le_of_lt U.rank_le_card_width (by simpa)
end Slice
