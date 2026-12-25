module
public import Mixed.Basis

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I] {U V : Sq I} {k l : I}

theorem rep_pair (hu : Orth U) (hv : Orth V) (h : k ≠ l)
    (he : ∀ j, j ≠ k → j ≠ l → V.col j = U.col j) (a : I → ℝ) :
    rep V a - rep U a = (a k - a l) • (proj (V.col k) - proj (U.col k)) := by
  have aux (b : I → ℝ) : rep V b - rep U b =
      b k • (proj (V.col k) - proj (U.col k)) +
      b l • (proj (V.col l) - proj (U.col l)) := by
    rw [rep_sum,rep_sum,← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (s₁ := {k,l}) (subset_univ _) (by
      intro j _ hj
      simp at hj
      rw [he j hj.1 hj.2,sub_self])]
    rw [Finset.sum_pair h,smul_sub,smul_sub]
  have e := aux (fun _ => 1)
  simp only [rep,diagonal_one,mul_one,hv.rev,hu.rev,sub_self,one_smul] at e
  rw [aux a,sub_smul]
  rw [eq_neg_of_add_eq_zero_right e.symm,smul_neg,← sub_eq_add_neg]

def turn (U : Sq I) (k l : I) (t : ℝ) : Sq I :=
  Matrix.of fun i j =>
    if j = k then ((√(1+t^2))⁻¹ • (U.col k + t • U.col l)) i
    else if j = l then ((√(1+t^2))⁻¹ • (U.col l - t • U.col k)) i
    else U i j

omit [Fintype I] in
theorem turn_col (U : Sq I) (k l j : I) (t : ℝ) :
    (turn U k l t).col j =
      if j = k then (√(1+t^2))⁻¹ • (U.col k + t • U.col l)
      else if j = l then (√(1+t^2))⁻¹ • (U.col l - t • U.col k)
      else U.col j := by
  ext i
  simp only [turn,col_apply,of_apply,ite_apply]

theorem turn_orth (hu : Orth U) (h : k ≠ l) (t : ℝ) : Orth (turn U k l t) := by
  have hq : (√(1+t^2))⁻¹ * ((√(1+t^2))⁻¹ * (1+t*t)) = 1 := by
    rw [← mul_assoc,← sq,inv_pow,sq_sqrt (by positivity),← sq,inv_mul_cancel₀ (by positivity)]
  unfold Orth
  ext i j
  change (turn U k l t).col i ⬝ᵥ (turn U k l t).col j = _
  rw [turn_col,turn_col,one_apply]
  by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hjk : j = k <;> by_cases hjl : j = l
  all_goals try solve | grind
  all_goals simp_all [hu.col_dot,smul_dotProduct,dotProduct_smul,add_dotProduct,
    dotProduct_add,sub_dotProduct,dotProduct_sub,h.symm]
  all_goals try simp_all [Ne.symm]
  all_goals try grind

theorem force_zero {x y : ℝ} (h : ∀ t : ℝ, x*t + y*t^2 ≤ 0) : x = 0 := by
  by_contra hn
  have hq := h (x/(1+|y|))
  field_simp at hq
  nlinarith [sq_pos_of_ne_zero hn,mul_le_mul_of_nonneg_left (neg_le_abs y) (sq_nonneg x)]

theorem turn_zero (hu : Orth U) (h : k ≠ l) (F : Sq I →ₗ[ℝ] ℝ)
    (hf : ∀ M, F Mᵀ = F M) (a : I → ℝ) (ha : a k ≠ a l)
    (hm : ∀ t, F (rep (turn U k l t) a) ≤ F (rep U a)) :
    F (vecMulVec (U.col k) (U.col l)) = 0 := by
  have he := hf (vecMulVec (U.col k) (U.col l))
  rw [transpose_vecMulVec] at he
  have hx : (a k - a l) * 2 * F (vecMulVec (U.col k) (U.col l)) = 0 := by
    apply force_zero (y := (a k - a l) * (F (proj (U.col l)) - F (proj (U.col k))))
    intro t
    have hs := sub_nonpos.mpr (hm t)
    rw [← map_sub,rep_pair hu (turn_orth hu h t) h (by
      intro j hj hj'
      simp [turn_col,hj,hj']),turn_col,ite_eq_left rfl] at hs
    simp only [proj,smul_vecMulVec,vecMulVec_smul,add_vecMulVec,vecMulVec_add,
      map_smul,map_sub,map_add,smul_eq_mul,he] at hs
    simp only [proj]
    rw [mul_left_comm t (√(1+t^2))⁻¹,← mul_add (√(1+t^2))⁻¹,← mul_assoc (√(1+t^2))⁻¹,← sq (√(1+t^2))⁻¹,inv_pow,sq_sqrt (by positivity)] at hs
    field_simp at hs
    linarith
  exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (sub_ne_zero.mpr ha) (by norm_num))

end Mixed
