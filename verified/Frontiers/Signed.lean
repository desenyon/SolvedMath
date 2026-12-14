import Frontiers.Pivots
noncomputable section
namespace Ice
open Finset Real Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A signed adjacency matrix on the same support obeys the same determinant bound. -/
theorem signed (A B : Matrix V V ℝ) (d : V → ℝ)
    (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (row : ∀ i, ∑ j, A i j ≤ d i)
    (loopless : ∀ i, A i i = 0) (sym : ∀ i j, B i j = B j i)
    (support : ∀ i j, |B i j| = A i j) :
    0 < (1 - normAdj B d).det ∧
    -log (1 - normAdj B d).det ≤ 2 * ∑ i, w (d i) / d i := by
  have h : (normAdj B d).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,normAdj,of_apply,sym j i,mul_comm (scale (d i))]
  have a (i j) : |normAdj B d i j| = normAdj A d i j := by
    simp only [normAdj,of_apply,abs_div,support,abs_of_pos
      (mul_pos (scalePos (hd i)) (scalePos (hd j)))]
  have z (i) : normAdj B d i i = 0 := by
    apply abs_eq_zero.mp;rw [a];simp [normAdj,loopless]
  have gap (y : V → ℝ) : (∑ i, y i ^2 / (1+d i^2)) ≤
      ∑ i, y i * (y i - (normAdj B d *ᵥ y) i) := by
    have b := normGap A d hd ha (fun i j => (support i j) ▸ abs_nonneg (B i j)) row (fun i => |y i|)
    simp only [sq_abs] at b
    refine b.trans (sum_le_sum fun i _ => ?_)
    simp only [mul_sub, ← sq,sq_abs,sub_le_sub_iff_left,mulVec,dotProduct,mul_sum]
    apply sum_le_sum;intro j _
    simpa only [abs_mul,a] using le_abs_self (y i * (normAdj B d i j * y j))
  have eq (i) : (normAdj B d * normAdj B d) i i = (normAdj A d * normAdj A d) i i := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply sum_congr rfl;intro j _
    rw [← a,← a j i]
    have t : normAdj B d j i = normAdj B d i j := by
      simp [normAdj,sym j i,mul_comm]
    rw [t,← sq,← sq,sq_abs]
  have t := matrixCost _ d hd h z gap
  simp only [eq] at t
  exact ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_left (normCost A d hd ha binary row) (by norm_num))⟩

omit [DecidableEq V] in
theorem minimum (p u t : V → ℝ) (hp : ∀ i, 0 < p i) (hu : ∀ i, 0 < u i)
    (pl : ∀ i, p i ≤ t i) (ul : ∀ i, u i ≤ t i) :
    (∑ i, log (t i / min (p i) (u i))) ≤
    -log (∏ i, p i / t i) + -log (∏ i, u i / t i) := by
  have ht i := lt_of_lt_of_le (hp i) (pl i)
  rw [Real.log_prod _ _ fun i _ => (div_pos (hp i) (ht i)).ne',
      Real.log_prod _ _ fun i _ => (div_pos (hu i) (ht i)).ne',
      ← sum_neg_distrib,← sum_neg_distrib,← sum_add_distrib]
  apply sum_le_sum;intro i _
  rw [← log_inv, ← log_inv (u i / t i), inv_div, inv_div]
  rcases le_total (p i) (u i) with h|h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (log_nonneg ((one_le_div (hu i)).mpr (ul i)))
  · rw [min_eq_right h];exact le_add_of_nonneg_left (log_nonneg ((one_le_div (hp i)).mpr (pl i)))

/-- Bounds for one off-diagonal and one diagonal entry in simultaneous
Schur complements. Upper-case variables refer to the signed form. -/
theorem schur (p P a A b B c C d D : ℝ) (hp : 0 < p) (pp : p ≤ P)
    (ha : |A| ≤ -a) (hb : |B| ≤ -b) (hc : |C| ≤ -c) (hd : d ≤ D) :
    |A-B*C/P| ≤ -(a-b*c/p) ∧ d-b^2/p ≤ D-B^2/P := by
  have hP := hp.trans_le pp
  have h := (abs_nonneg B).trans hb
  have u : |B*C|/P ≤ b*c/p := by
    rw [abs_mul,← neg_mul_neg b c]
    exact div_le_div₀ (mul_nonneg h ((abs_nonneg C).trans hc)) (mul_le_mul hb hc (abs_nonneg _) h) hp pp
  have t : B^2/P ≤ b^2/p := by
    refine div_le_div₀ (sq_nonneg b) ?_ hp pp
    simpa using (pow_le_pow_left₀ (abs_nonneg B) hb 2)
  refine ⟨(abs_sub _ _).trans ?_,sub_le_sub hd t⟩
  rw [abs_div,abs_of_pos hP]
  linarith
end Ice
