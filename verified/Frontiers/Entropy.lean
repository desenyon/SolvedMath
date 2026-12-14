import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Spectral bound for the pinned, normalized Laplacian of any simple graph.
A is an adjacency matrix, d is its row sum. The graph may be disconnected. -/
noncomputable section
namespace Ice
open Finset Real Matrix
variable {V : Type} [Fintype V]

def w (t : ℝ) := 1 + log t
lemma wge {t : ℝ} (ht : 1 ≤ t) : 1 ≤ w t := le_add_of_nonneg_right (log_nonneg ht)
lemma wdiv {t u : ℝ} (ht : 1 ≤ t) (hu : t ≤ u) : w u / u ≤ w t / t := by
  have a : 0 < t := by linarith
  have b : 0 < u := by linarith
  have m := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at m
  have l := (le_div_iff₀ a).mp (show log u - log t + 1 ≤ u / t by linarith)
  rw [div_le_div_iff₀ b a]
  unfold w
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (log_nonneg ht)]

lemma edge {t u : ℝ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (w t + w u) / (t*u) ≤ w t / t^2 + w u / u^2 := by
  have a : 0 < t := by linarith
  have b : 0 < u := by linarith
  have c : 0 ≤ (w t/t - w u/u) * (1/t - 1/u) := by
    rcases le_total t u with h|h
    · exact mul_nonneg (sub_nonneg.mpr (wdiv ht h)) (sub_nonneg.mpr (one_div_le_one_div_of_le a h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (wdiv hu h))
        (sub_nonpos.mpr (one_div_le_one_div_of_le b h))
  rw [← sub_nonneg]
  convert c using 1
  ring

lemma spectralCost (x L : ℝ) (l : 1 ≤ L) (p : 0 < 1-x)
    (h : -log (1-x) ≤ 2*L-1) :
    -log (1-x) - x ≤ 2*x^2*L := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,inv_eq_one_div,le_sub_iff_add_le,le_div_iff₀ p] at e
  by_cases hx : x ≤ 0
  · have m : -log (1-x) - x ≤ x^2 := by
      apply le_of_mul_le_mul_right _ p
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr l)]
  · nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+x by linarith),
       mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma gapCost (d r : V → ℝ) (hd : ∀ i, 1 ≤ d i) (hr : ∀ i, 0 ≤ r i)
    (tot : ∑ i, r i = 1) (x : ℝ)
    (gap : (∑ i, r i / (1+d i^2)) ≤ 1-x) :
    0 < 1-x ∧ -log (1-x) - x ≤ 2*x^2*(∑ i, r i * w (d i)) := by
  have pos : 0 < 1-x := by
    apply lt_of_lt_of_le _ gap
    have h : ∃ j, 0 < r j := by
      by_contra! z
      have := sum_nonpos (s:=univ) (fun j _ => z j)
      linarith
    obtain ⟨j, jpos⟩ := h
    exact sum_pos' (fun i _ => div_nonneg (hr i) (by positivity))
      ⟨j,mem_univ _,by positivity⟩
  refine ⟨pos,spectralCost _ _ ?_ pos ?_⟩
  · exact tot ▸ (show (∑ i, r i) ≤ ∑ i, r i * w (d i) from
      sum_le_sum fun i _ => le_mul_of_one_le_right (hr i) (wge (hd i)))
  have key (i : V) :
      r i * (-log (1-x) + 1 - 2*w (d i)) ≤ (r i / (1+d i^2)) / (1-x) - r i := by
    have a : 0 < d i := by linarith [hd i]
    have e := log_le_sub_one_of_pos (show 0 < (1+d i^2)⁻¹ / (1-x) by positivity)
    rw [log_div (by positivity) pos.ne',log_inv] at e
    have l := log_le_log (by positivity : 0 < 1 + d i^2)
      (show 1 + d i^2 ≤ 2*d i^2 by nlinarith [hd i])
    rw [log_mul (by norm_num) (by positivity), log_pow] at l
    norm_num at l
    have q : -log (1-x) + 1 - 2*w (d i) ≤ (1+d i^2)⁻¹ / (1-x) - 1 := by
      unfold w; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul_of_nonneg_left q (hr i) using 1
    ring
  have m := sum_le_sum (s:=univ) (fun i _ => key i)
  simp only [mul_sub, sum_sub_distrib, ← sum_div, ← sum_mul, tot, one_mul] at m
  have s : (∑ i, r i * (2 * w (d i))) = 2 * ∑ i, r i * w (d i) := by
    rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [s] at m
  linarith [(div_le_one pos).mpr gap]

variable [DecidableEq V]
lemma matrixCost (B : Matrix V V ℝ) (d : V → ℝ) (hd : ∀ i, 1 ≤ d i)
    (sym : B.IsHermitian) (diag : ∀ i, B i i = 0)
    (gap : ∀ y : V → ℝ, (∑ i, y i ^2 / (1+d i^2)) ≤
      ∑ i, y i * (y i - (B *ᵥ y) i)) :
    0 < (1-B).det ∧ -log (1-B).det ≤ 2 * ∑ i, w (d i) * (B*B) i i := by
  let U : Matrix V V ℝ := sym.eigenvectorUnitary
  let x := sym.eigenvalues
  have s : B = U * diagonal x * star U := sym.spectral_theorem
  have l : star U * U = 1 := unitary.coe_star_mul_self sym.eigenvectorUnitary
  have r : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp sym.eigenvectorUnitary.2)
  have col (j : V) : ∑ i, U i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, sq] using congrArg (fun M : Matrix V V ℝ => M j j) l
  have ev (j) : B *ᵥ (fun i => U i j) = x j • (fun i => U i j) := sym.mulVec_eigenvectorBasis j
  have g (j) : (∑ i, U i j ^ 2 / (1+d i^2)) ≤ 1-x j := by
    have t := gap (fun i => U i j)
    rw [ev] at t
    refine t.trans ?_
    calc
      _ = ∑ i, U i j ^2 * (1-x j) := by
        apply sum_congr rfl; intro i _;simp only [Pi.smul_apply, smul_eq_mul];ring
      _ ≤ _ := by rw [← sum_mul,col,one_mul]
  have k (j) := gapCost d (fun i => U i j ^2) hd (fun _ => sq_nonneg _) (col j) (x j) (g j)
  have det : (1-B).det = ∏ j, (1-x j) := by
    have e : 1-B = U * diagonal (fun j => 1-x j) * star U := by
      rw [← diagonal_sub,diagonal_one,mul_sub,mul_one,sub_mul,r,← s]
    rw [e,det_mul,det_mul,mul_right_comm,← det_mul,r,det_one,one_mul,det_diagonal]
  rw [det]
  refine ⟨prod_pos (fun j _ => (k j).1),?_⟩
  have tr : ∑ j, x j = 0 := by
    have e := congrArg Matrix.trace s
    rw [trace_mul_cycle,l,one_mul,trace_diagonal] at e
    rw [← e];simp [Matrix.trace,diag]
  have bb (i) : (B*B) i i = ∑ j, U i j ^ 2 * x j ^ 2 := by
    have e : B*B = U * diagonal (fun j => x j ^2) * star U := by
      rw [s,Matrix.mul_assoc,← Matrix.mul_assoc (star U),← Matrix.mul_assoc (star U),l,one_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
      simp [sq]
    rw [e,Matrix.mul_apply]
    apply sum_congr rfl;intro j _;rw [Matrix.mul_diagonal,Matrix.star_apply,star_trivial]; ring
  have h := sum_le_sum (s:=univ) (fun j _ => (k j).2)
  rw [sum_sub_distrib,sum_neg_distrib,tr,sub_zero] at h
  rw [Real.log_prod _ _ (fun j _ => (k j).1.ne')]
  refine h.trans_eq ?_
  simp only [bb,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _;apply sum_congr rfl;intros;ring
end Ice
