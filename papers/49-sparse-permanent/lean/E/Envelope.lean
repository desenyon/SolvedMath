module
public import E.Transform

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical

theorem tiny_exp {x : ℝ} (a : 0 ≤ x) : exp (-x) ≤ 1/(1+x) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp x])

theorem envelope {s r t n d u : ℝ} (ht : 0 < t) (hn : 0 < n) (hl : 16 ≤ t*n)
    (hr : 0 ≤ r) (hs : r ≤ s) (hd : r ≤ d) (hu : n-2*s ≤ u) :
    n^2 * exp (-(t*s)) ≤ u^2 - (t/(2+t*d))*(u^2*r) + n^2 * exp (-(t*n/8)) := by
  have pd : 0 < 2+t*d := by have := hr.trans hd; positivity
  have bound : exp (-(t*s/2)) ≤ 1 - t*r/(2+t*d) := by
    apply (exp_le_exp.mpr (show -(t*s/2) ≤ -(t*r/2) by gcongr)).trans
    apply (tiny_exp (by positivity)).trans
    have h := mul_le_mul_of_nonneg_left hd ht.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg ht.le hr)]
  rw [show u^2 - t/(2+t*d)*(u^2*r) = u^2 * (1-t*r/(2+t*d)) by ring]
  by_cases g : n/8 ≤ s
  · apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) ((exp_pos _).le.trans bound))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left g ht.le]
  have h : 0 ≤ s := hr.trans hs
  have help : n^2 * exp (-(t*s/2)) ≤ u^2 := by
    apply (mul_le_mul_of_nonneg_left (tiny_exp (show 0 ≤ t*s/2 by positivity)) (sq_nonneg n)).trans
    have q : 0 ≤ n-2*s := by linarith
    apply le_trans _ (pow_le_pow_left₀ q hu 2)
    have w : n^2 * (1 / (1+t*s/2)) ≤ n * (n - 4*s) := by
      have u' : 16*s ≤ t*n*s := mul_le_mul_of_nonneg_right hl h
      have v : 8*s*(t*s) ≤ n*(t*s) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      field_simp
      nlinarith
    nlinarith [sq_nonneg s]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [show -(t*s) = -(t*s/2) + -(t*s/2) by ring,exp_add,← mul_assoc]
  exact mul_le_mul help bound (exp_pos _).le (sq_nonneg _)

variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
def countHit (v : I → G) (χ : CharF G) (S : Finset I) := ∑ i ∈ S, ind (χ (v i) ≠ 1)

omit [Fintype I] [Fintype G] in
theorem count_nn (v : I → G) (χ : CharF G) (S : Finset I) : 0 ≤ countHit v χ S :=
  sum_nonneg fun _ _ => ind_nonneg _

theorem amp_lower (v : I → G) (χ : CharF G) :
    size I - 2 * countHit v χ univ ≤ ‖∑ i, χ (v i)‖ := by
  have e (i : I) : 1 - 2 * ind (χ (v i) ≠ 1) ≤ (χ (v i)).re := by
    by_cases a : χ (v i) = 1
    · simp [a]
    rw [yes a]
    have g := Complex.re_le_norm (-χ (v i))
    rw [Complex.neg_re,norm_neg,χ.norm_apply] at g
    linarith
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  simpa only [size,countHit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← mul_sum] using (sum_le_sum (s:=univ) fun i _ => e i)

theorem amp_bound [Nonempty I] (v : I → G) (χ : CharF G) (S : Finset I) {t : ℝ}
    (ht : 0 < t) (hl : 16 ≤ t * size I) :
    size I ^ 2 * exp (-(t * countHit v χ univ)) ≤
    amp v χ - (t/(2+t*S.card)) * (amp v χ * countHit v χ S) +
    size I ^ 2 * exp (-(t * size I/8)) := by
  apply envelope ht (size_pos I) hl (count_nn v χ S) _ _ (amp_lower v χ)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ind_nonneg _)
  simpa [countHit] using (sum_le_sum (s:=S) fun i _ => ind_le_one (χ (v i) ≠ 1))
