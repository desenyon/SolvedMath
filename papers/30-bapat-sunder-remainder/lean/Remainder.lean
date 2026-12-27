module
public import M.RealArray

@[expose] public section
noncomputable section
namespace Remainder
open Real Asymptotics Filter

theorem finite_bounds (n : ℕ) (hn : 1000000 ≤ n) (hl : tax < log n) :
    (log n - tax)/2 - reserve ≤ bReal n ∧ bReal n ≤ log n / 2 + 5/2 :=
  ⟨bReal_lower (width_ok hn) hl, bReal_upper (by omega)⟩

theorem real_remainder :
    (fun n : ℕ => bReal n - Real.log n / 2) =O[atTop] (fun _ => (1:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨max (tax/2 + reserve) (5/2),?_⟩
  have v : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000000,v.eventually (eventually_gt_atTop tax)]
    with n hn hl
  obtain ⟨a,b⟩ := finite_bounds n hn hl
  rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
  constructor
  · linarith only [a,le_max_left (tax/2 + reserve) (5/2)]
  · linarith only [b,le_max_right (tax/2 + reserve) (5/2)]

end Remainder
