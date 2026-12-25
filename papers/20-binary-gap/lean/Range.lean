module
public import Range.LogFac
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
namespace BinaryRange
open Real Asymptotics Filter

theorem estimate (n : ℕ) (hn : 3 ≤ n) :
    |log (gap n) - (n*log n - n)| ≤ 62*(log n)^2 := by
  have hn' : 0<n := by omega
  obtain ⟨ha,hb⟩ := finite_bounds n hn'
  have hc := (gap_spec n).1
  have hp : 0<(n:ℝ) := by exact_mod_cast hn'
  have hg : 0<(gap n:ℝ) := by exact_mod_cast hc
  have hf := Nat.factorial_pos n
  have hf' : (0:ℝ)<n.factorial := by exact_mod_cast hf
  obtain ⟨hlo,hup⟩ := log_fac_est n (by omega)
  have hu := log_le_log hg (show (gap n:ℝ)≤2*n.factorial by
    exact_mod_cast (show gap n ≤ 2*n.factorial by omega))
  rw [log_mul (by norm_num) hf'.ne'] at hu
  have he : n.factorial ≤ gap n * n^overhead n :=
    (fac_drop n _ hn').trans (Nat.mul_le_mul_right _ ha.le)
  have hl := log_le_log hf' (show (n.factorial:ℝ)≤gap n*(n:ℝ)^overhead n by exact_mod_cast he)
  rw [log_mul hg.ne' (by positivity),log_pow] at hl
  have hln := log_le_log (by norm_num) (show (2:ℝ)≤n by exact_mod_cast (show 2≤n by omega))
  have hhalf := log2_lower.trans hln
  have hscale := mul_le_mul_of_nonneg_right (scale n hn) (show 0≤log n by linarith)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (log n - 1/2)]

theorem second_order :
    (fun n : ℕ => log (gap n) - (n*log n - n)) =O[atTop] (fun n => (log n)^2) := by
  refine IsBigO.of_bound 62 ((eventually_ge_atTop 3).mono fun n hn => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log n))]
  exact estimate n hn

end BinaryRange
