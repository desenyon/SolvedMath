module
public import L.Layers
@[expose] public section
noncomputable section
namespace Lag.Layers
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def solution (i : ℕ) (a : Data E) := ∑' n, term i n a
def rate (i : ℕ) (a v : Data E) := fderiv ℝ (solution i) a v

theorem term_sum (a : Data E) (i : ℕ) : HasSum (fun n => term i n a) (solution i a) :=
  (Summable.of_norm_bounded ((env_sum (norm_nonneg a) i).mul_right ‖a‖)
    (fun n => (estimates a a le_rfl i n).1)).hasSum

omit [CompleteSpace E] in
theorem op_bound {a : Data E} {R : ℝ} (ha : ‖a‖ ≤ R) (i n : ℕ) :
    ‖fderiv ℝ (term i n) a‖ ≤ env R i n :=
  ContinuousLinearMap.opNorm_le_bound _ (env_pos ((norm_nonneg _).trans ha) _ _)
    fun v => (estimates a v ha i n).2

theorem solve_diff (i : ℕ) (a : Data E) : HasFDerivAt (solution i)
    (∑' n, fderiv ℝ (term i n) a) a := by
  let R := ‖a‖+1
  have hr : 0 < R := by unfold R;positivity
  have hm : a ∈ Metric.ball (0:Data E) R := by simp [Metric.mem_ball,R]
  apply hasFDerivAt_tsum_of_isPreconnected (f:=term i) (f':=fun n => fderiv ℝ (term i n))
    (env_sum hr.le i) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n x _ => (term_diff _ _ _).hasFDerivAt) _ hm (term_sum a i).summable hm
  intro n x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact op_bound hx.le i n

theorem field_sum (a v : Data E) (i : ℕ) : HasSum (fun n => field i n a v) (rate i a v) := by
  have hh : Summable fun n => fderiv ℝ (term i n) a :=
    Summable.of_norm_bounded (f:=fun n => fderiv ℝ (term (E:=E) i n) a) (env_sum (norm_nonneg a) i) (op_bound (a:=a) le_rfl i)
  rw [rate,(solve_diff i a).fderiv]
  exact ((ContinuousLinearMap.apply ℝ E v).hasSum hh.hasSum)

theorem solve_eq (i : ℕ) (a : Data E) :
    solution i a = coef i a + unit i • move i a (solution (i+1) a) := by
  have h := ((move i a).hasSum (term_sum a (i+1))).const_smul (unit i)
  have he := (hasSum_nat_add_iff (f:=fun n => term i n a) 1).mp h
  rw [add_comm]
  simpa [term] using (term_sum a i).unique he

theorem rate_eq (i : ℕ) (a v : Data E) :
    rate i a v = coef i v + unit i • (move i a (rate (i+1) a v) +
      move i v (solution (i+1) a)) := by
  have h := (((move i a).hasSum (field_sum a v (i+1))).add
    ((move i v).hasSum (term_sum a (i+1)))).const_smul (unit i)
  have he := (hasSum_nat_add_iff (f:=fun n => field i n a v) 1).mp (by
    simp_rw [field_next];exact h)
  rw [add_comm]
  simpa [field_zero] using (field_sum a v i).unique he

theorem along (i : ℕ) {f : ℝ → Data E} {v : Data E} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => solution i (f y)) (rate i (f x) v) x :=
  (solve_diff i (f x)).differentiableAt.hasFDerivAt.comp_hasDerivAt x h
end Lag.Layers
