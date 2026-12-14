import Frontiers.CircleMoment
/-! Sum the central binomial moments with exponential weights.
A shift of one or two places in the exponential series controls the error. -/
noncomputable section
namespace Ice
open Torus Finset Real AddCircle MeasureTheory Filter Topology

def wt (a : ℝ) (i : ℕ) := a^i / i.factorial
lemma wt_nn {a : ℝ} (ha : 0 ≤ a) (i) : 0 ≤ wt a i := by unfold wt;positivity

lemma shifted_sum {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) :
    (∑ i ∈ range n, wt a (i+k)) ≤ exp a := by
  have h : (∑ i ∈ range (k+n), wt a i) ≤ exp a := sum_le_exp_of_nonneg ha _
  rw [sum_range_add] at h
  simp_rw [Nat.add_comm _ k]
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => wt_nn ha i)).trans h

lemma shift_cost {a : ℝ} (ha : 0 < a) (i : ℕ) :
    wt a i * (1/((i:ℝ)+1) + 6/(((i:ℝ)+1)*(i+2))) =
      (1/a) * wt a (i+1) + (6/a^2) * wt a (i+2) := by
  unfold wt
  rw [Nat.factorial_succ, Nat.factorial_succ (i+1), Nat.factorial_succ]
  push_cast
  rw [pow_succ,pow_succ a (i+1),pow_succ]
  field_simp;ring

theorem series_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    π * (∑ i ∈ range n, wt a i * prob (2*i))^2 ≤
      exp a ^ 2 * (1/a + 6/a^2) := by
  have h (i) := wt_nn ha.le i
  have c := sum_mul_sq_le_sq_mul_sq (range n) (fun i => √(wt a i))
    (fun i => √(wt a i) * prob (2*i))
  simp only [← mul_assoc,← sq,mul_pow,sq_sqrt (h _)] at c
  have m : (∑ i ∈ range n, wt a i) ≤ exp a := sum_le_exp_of_nonneg ha.le _
  have b : π * (∑ i ∈ range n, wt a i * prob (2*i)^2) ≤ exp a * (1/a + 6/a^2) := by
    rw [mul_sum]
    refine (sum_le_sum (g:= fun i => (1/a)*wt a (i+1)+(6/a^2)*wt a (i+2)) ?_).trans ?_
    · intro i _
      simp only [← shift_cost ha i];rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (central_upper i) (h i)
    rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add (exp a),mul_comm (exp a),
        mul_comm (exp a)]
    exact add_le_add (mul_le_mul_of_nonneg_left (shifted_sum ha.le _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (shifted_sum ha.le _ _) (by positivity))
  refine (mul_le_mul_of_nonneg_left c pi_pos.le).trans ?_
  rw [mul_left_comm,sq (exp a),mul_assoc (exp a)]
  exact mul_le_mul m b (mul_nonneg pi_pos.le
    (sum_nonneg fun i _ => mul_nonneg (h _) (sq_nonneg _))) (exp_pos a).le

def J (v : ℂ) (a : ℝ) := ∫ x : T, exp (a * (chord v x - 1))
lemma chord_cont (v : ℂ) : Continuous (chord v) :=
  (((unit_cont.add continuous_const).norm.pow 2).div_const _)

theorem chord_bound {a : ℝ} (ha : 0 < a) {v : ℂ} (hv : ‖v‖ = 1) :
    π * J v a ^ 2 ≤ (1/a + 6/a^2) := by
  let S (n : ℕ) (x : T) := ∑ i ∈ range n, wt a i * chord v x ^ i
  have h (n) (x) : S n x = ∑ i ∈ range n, (a*chord v x)^i / i.factorial := by
    simp [S,wt,mul_pow,div_mul_eq_mul_div]
  have m (n) : Continuous (S n) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul ((chord_cont _).pow _)
  have t : Tendsto (fun n => ∫ x, S n x) atTop (𝓝 (∫ x : T, exp (a * chord v x))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => exp a)
      (fun n => (m n).aestronglyMeasurable) (integrable_const _)
    · intro n;apply Eventually.of_forall;intro x
      rw [Real.norm_of_nonneg (show 0 ≤ S n x from sum_nonneg fun i _ =>
          mul_nonneg (wt_nn ha.le _) (pow_nonneg (chord_nn _ _) _)),h]
      exact (sum_le_exp_of_nonneg (mul_nonneg ha.le (chord_nn _ _)) n).trans
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right ha.le (chord_one hv _)))
    apply Eventually.of_forall;intro x;simp_rw [h,Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).tendsto_sum_nat
  have b := le_of_tendsto ((t.pow 2).const_mul π) (b:=exp a ^ 2 * (1/a + 6/a^2))
    (Eventually.of_forall (fun n => by
      change π * (∫ x, S n x)^2 ≤ _
      unfold S;rw [integral_finset_sum]
      · simp_rw [integral_const_mul,chord_moment hv];exact series_bound ha _
      intro i _
      exact (continuous_const.mul ((chord_cont _).pow i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))
  unfold J
  simp_rw [mul_sub,mul_one,Real.exp_sub]
  rw [integral_div,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (exp a ^ 2)]
  exact b
end Ice
