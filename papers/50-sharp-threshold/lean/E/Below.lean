module
public import E.Prime

@[expose] public section
noncomputable section
namespace Expo
open Real Filter Data Finset
open scoped Classical Topology

theorem thin_nonzero (F : Type) [Field F] [Fintype F] {n : ℕ} {p : ℝ}
    (h : 0 ≤ p) (a : 1 < (n:ℝ)) (b : n*p ≤ log n)
    (r : log n / n ≤ 1/2) (d : (log n)^2/n ≤ 1/2) :
    |law F n p 0 - 1| ≤ exp (-exp (log n - n*p - 1)) := by
  have t : 0 < (n:ℝ) := by linarith
  have l : p ≤ 1/2 := ((le_div_iff₀ t).mpr (by linarith : p*n ≤ log n)).trans r
  have small : 2*n*p^2 ≤ 1 := by
    rw [div_le_iff₀ t] at d
    have f := pow_le_pow_left₀ (mul_nonneg t.le h) b 2
    apply le_of_mul_le_mul_left _ t
    linarith only [d,f]
  have e : -(p+2*p^2) ≤ log (1-p) := by
    have y := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1-p by linarith))
    rw [log_inv] at y
    have g : (1-p)⁻¹ ≤ 1+p+2*p^2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg p)]
    linarith
  have u : p ≤ 1 := by linarith
  have s : law F n p 0 ≤ 1 := (graph_law h u _).trans_le (pr_le _ _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr s)]
  apply (nonzero_cost F n h u).trans
  rw [exp_le_exp,neg_le_neg_iff]
  calc
    _ ≤ exp (log n + n*log (1-p)) := by
      rw [exp_le_exp]
      linarith only [small,mul_le_mul_of_nonneg_left e t.le]
    _ = _ := by rw [exp_add,exp_nat_mul,exp_log t,exp_log (by linarith : 0 < 1-p)]

theorem below (F : Type) [Field F] [Fintype F] (p : ℕ → ℝ) (h : ∀ n, 0 ≤ p n)
    (g : Tendsto (fun n : ℕ => log n - n*p n) atTop atTop) :
    Tendsto (fun n => law F n (p n) 0) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have t := (logpow 2).comp tendsto_natCast_atTop_atTop
  have u := (logpow 1).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,g.eventually (eventually_ge_atTop 0),
    g.eventually (eventually_gt_atTop (1+log (1+|log ε|))),
    t.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    u.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n a b c d f
  have x : 1 < (n:ℝ) := by exact_mod_cast a
  rw [Real.dist_eq]
  refine (thin_nonzero F (h n) x (sub_nonneg.mp b)
    (by simpa only [Function.comp_apply,pow_one] using f) d).trans_lt ?_
  rw [← lt_log_iff_exp_lt he]
  have q := (log_lt_iff_lt_exp (by positivity : 0 < 1+|log ε|)).mp
    (by linarith only [c] : log (1+|log ε|) < log n - n*p n - 1)
  linarith [neg_le_abs (log ε)]
