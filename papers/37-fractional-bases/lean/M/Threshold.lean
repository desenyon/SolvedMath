module
public import M.Rows

@[expose] public section
noncomputable section
namespace Bases
open Real

def threshold : ℕ := 2 * 10^22

theorem valid {p : ℕ} (hp : threshold ≤ p) : Good p := by
  have hn : 8 ≤ p := le_trans (by norm_num [threshold] : 8 ≤ threshold) hp
  refine ⟨hn,?_⟩
  have hu : level ≤ exp (-(1/10^16)) := by
    unfold level
    linarith [add_one_le_exp (-(1/10^16))]
  have he : (10:ℝ)^20 ≤ exp 180 := by
    rw [show (180:ℝ) = ↑(20:ℕ) * 9 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 9]) _
  have hpos : 0 < (10:ℝ)^20 * cutoff := mul_pos (by norm_num) cutoff_pos
  apply le_trans (pow_le_pow_left₀ (by norm_num [level]) hu _)
  rw [←exp_nat_mul,tiny,le_div_iff₀ hpos]
  unfold cutoff
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (exp_pos _).le) (exp_pos _).le)
  rw [←exp_add,←exp_add,exp_le_one_iff,Nat.cast_sub hn]
  have h : (2:ℝ)*10^22 ≤ p := by exact_mod_cast hp
  push_cast
  linarith

end Bases
