module
public import M.Correlation

@[expose] public section
noncomputable section
namespace Remainder
open Matrix Finset Modulus Equiv Real
open scoped Matrix ComplexConjugate
variable {K : Type} [Fintype K] [DecidableEq K] {n l : ℕ}

def scaled (A : Matrix K K ℝ) (d : K → ℝ) := diagonal d * A * diagonal d

theorem scale_psd {A : Matrix K K ℝ} (h : A.PosSemidef) (d : K → ℝ) :
    (scaled A d).PosSemidef := by
  have b := h.mul_mul_conjTranspose_same (diagonal d)
  rw [diagonal_conjTranspose,star_trivial] at b
  exact b

theorem scale_term (A : Matrix K K ℝ) (d : K → ℝ) (σ : Perm K) :
    term (scaled A d) σ = (∏ i, d i)^2 * term A σ := by
  unfold scaled term
  simp only [mul_diagonal,diagonal_mul,prod_mul_distrib,Equiv.prod_comp σ d]
  ring

theorem scale_per (A : Matrix K K ℝ) (d : K → ℝ) :
    (scaled A d).permanent = (∏ i, d i)^2 * A.permanent := by
  rw [permanent,permanent,mul_sum]
  exact sum_congr rfl fun σ _ => scale_term A d σ

theorem scale_quad (A : Matrix K K ℝ) (d : K → ℝ) (t : K → ℂ) :
    (quad (liftA (scaled A d)) t).re = (∏ i, d i)^2 * (quad (liftA A) t).re := by
  simp only [quad,Complex.re_sum,term_lift,scale_term,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_sum,mul_assoc]

theorem normalized_witness (A : Matrix (Fin n) (Fin n) ℝ)
    (h : A.PosSemidef) (hd : ∀ i, 0 < A i i)
    (t : Fin n → ℂ) (ht : 0 < size t^2) (hn : 1 ≤ n)
    (c : ℝ) (hc : c * A.permanent * size t ^ 2 ≤ (quad (liftA A) t).re) :
    ∃ x ∈ scores n, c ≤ x := by
  let d := fun i => (√(A i i))⁻¹
  have e : Correlation (scaled A d) := by
    refine ⟨scale_psd h d,fun i => ?_⟩
    rw [scaled,mul_diagonal,diagonal_mul]
    have p := hd i
    unfold d
    field_simp
    rw [sq_sqrt p.le]
  refine ⟨relative e,⟨scaled A d,e,rfl⟩,?_⟩
  apply (le_div_iff₀ (per_positive hn e)).mpr
  apply le_of_mul_le_mul_right _ ht
  refine le_trans ?_ (form_upper e.1.1 t)
  rw [scale_quad,scale_per]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (∏ i, d i))]

omit [DecidableEq K] in
theorem relabel_size (e : Fin n ≃ K) (t : K → ℂ) : size (t ∘ e)^2 = size t^2 := by
  rw [size_sq,size_sq]
  exact Equiv.sum_comp e (fun i => ‖t i‖^2)

theorem any_witness (A : Matrix K K ℝ) (h : A.PosSemidef) (hd : ∀ i, 0 < A i i)
    (t : K → ℂ) (ht : 0 < size t ^ 2) (hn : 1 ≤ n) (he : Fintype.card K = n)
    (c : ℝ) (hc : c * A.permanent * size t ^ 2 ≤ (quad (liftA A) t).re) :
    c ≤ bReal n := by
  let e := (Fintype.equivFinOfCardEq he).symm
  have g : liftA (A.submatrix e e) = (liftA A).submatrix e e := rfl
  have p : 0 < size (t ∘ e)^2 := by rw [relabel_size]; exact ht
  have u := normalized_witness (A.submatrix e e) (h.submatrix _) (fun i => hd (e i))
    (t ∘ e) p hn c
  rw [g,quad_sub,relabel A e,relabel_size] at u
  obtain ⟨x,hx,le⟩ := u hc
  exact le.trans (le_csSup ⟨_,scores_upper hn⟩ hx)

end Remainder
