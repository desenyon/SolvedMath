import Frontiers.Entropy

noncomputable section
namespace Ice
open Finset Real Matrix
variable {V : Type} [Fintype V]
variable (A : Matrix V V ℝ) (d : V → ℝ)
def scale (t : ℝ) := √(t+1/t)
def normAdj : Matrix V V ℝ := Matrix.of fun i j => A i j / (scale (d i) * scale (d j))
lemma scalePos {t : ℝ} (h : 1 ≤ t) : 0 < scale t := by
  have : 0 < t := by linarith
  unfold scale;positivity
lemma ss {t : ℝ} (h : 1 ≤ t) : scale t ^2 = t+1/t := by
  have : 0 < t := by linarith
  exact Real.sq_sqrt (by positivity)
lemma pinId {t : ℝ} (h : 1 ≤ t) (y : ℝ) :
    y^2 - y^2/(1+t^2) = t*(y/scale t)^2 := by
  have a : 0 < t := by linarith
  rw [div_pow,ss h]
  field_simp; ring

lemma symSum (ha : ∀ i j, A i j = A j i) (row : ∀ i, ∑ j, A i j = d i)
    (f : V → ℝ) : (∑ i, ∑ j, A i j * (f i + f j)) = 2 * ∑ i, d i * f i := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, row]
  conv_lhs => rhs; rw [sum_comm]
  have col (j) : ∑ i, A i j = d j := by simp_rw [fun i => ha i j];exact row j
  simp only [← sum_mul,col,two_mul]

lemma symSumLe (ha : ∀ i j, A i j = A j i) (row : ∀ i, ∑ j, A i j ≤ d i)
    (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ j, A i j * (f i + f j)) ≤ 2 * ∑ i, d i * f i := by
  rw [symSum A (fun i => ∑ j, A i j) ha (fun _ => rfl) f]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (row i) (hf i)) (by norm_num)

lemma normGap (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (hn : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ d i) (y : V → ℝ) :
    (∑ i, y i ^2 / (1+d i^2)) ≤ ∑ i, y i * (y i - (normAdj A d *ᵥ y) i) := by
  let t i := y i / scale (d i)
  have h : 2 * ∑ i, y i * (normAdj A d *ᵥ y) i ≤ 2 * ∑ i, d i * (t i)^2 := by
    refine le_trans ?_ (symSumLe A d ha row (fun i => t i ^2) (fun _ => sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum;intro i _
    simp only [mulVec,dotProduct,mul_sum,normAdj,of_apply]
    apply sum_le_sum; intro j _
    convert mul_le_mul_of_nonneg_left
      (show 2*(t i*t j) ≤ t i^2+t j^2 by nlinarith [sq_nonneg (t i - t j)]) (hn i j) using 1
    unfold t;ring
  have q : (∑ i, d i * (t i)^2) = (∑ i, y i^2) - ∑ i, y i^2/(1+d i^2) := by
    rw [← sum_sub_distrib];exact sum_congr rfl (fun i _ => (pinId (hd i) (y i)).symm)
  simp only [mul_sub, sum_sub_distrib, ← sq]
  linarith

lemma normCost (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (row : ∀ i, ∑ j, A i j ≤ d i) :
    (∑ i, w (d i) * (normAdj A d * normAdj A d) i i) ≤ ∑ i, w (d i) / d i := by
  let B := normAdj A d
  let t i := w (d i) / d i ^ 2
  have s : (∑ i, ∑ j, A i j * (t i + t j)) ≤ 2 * ∑ i, w (d i) / d i := by
    refine (symSumLe A d ha row t (fun i => div_nonneg
      (by linarith [wge (hd i)]) (sq_nonneg _))).trans_eq ?_
    congr 1;apply sum_congr rfl; intro i _
    have : 0 < d i := by linarith [hd i]
    unfold t;field_simp;ring
  have e : (∑ i, ∑ j, (w (d i) + w (d j)) * (B i j * B j i)) =
      2 * ∑ i, w (d i) * (B*B) i i := by
    simp only [add_mul,sum_add_distrib]
    conv_lhs => rhs;rw [sum_comm]
    rw [two_mul]
    congr 1
    · simp [Matrix.mul_apply, mul_sum]
    · simp [Matrix.mul_apply, mul_sum, mul_comm]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  refine le_trans ?_ s
  rw [← e]
  apply sum_le_sum; intro i _;apply sum_le_sum;intro j _
  simp only [B,normAdj,of_apply,← ha i j]
  rcases binary i j with a|a
  · simp [a]
  rw [a, one_mul, one_div, one_div, ← mul_inv, mul_comm (scale (d j)) (scale (d i)),
      ← sq, mul_pow,ss (hd i),ss (hd j),← div_eq_mul_inv]
  have di : 0 < d i := by linarith [hd i]
  have dj : 0 < d j := by linarith [hd j]
  exact le_trans (div_le_div_of_nonneg_left (by linarith [wge (hd i),wge (hd j)]) (by positivity)
    (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      dj.le (by positivity))) (edge (hd i) (hd j))

variable [DecidableEq V]
theorem pinned (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (row : ∀ i, ∑ j, A i j ≤ d i)
    (loopless : ∀ i, A i i = 0) :
    0 < (1 - normAdj A d).det ∧
    -log (1 - normAdj A d).det ≤ 2 * ∑ i, w (d i) / d i := by
  have h : (normAdj A d).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,normAdj,of_apply,ha j i,mul_comm (scale (d i))]
  have t := matrixCost (normAdj A d) d hd h (by simp [normAdj,loopless])
    (normGap A d hd ha (by intro i j;rcases binary i j with a|a <;> simp [a]) row)
  exact ⟨t.1,t.2.trans (mul_le_mul_of_nonneg_left (normCost A d hd ha binary row) (by norm_num))⟩
end Ice
