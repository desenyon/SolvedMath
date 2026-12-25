module
public import Range.Gap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
noncomputable section
namespace BinaryRange
open Real

theorem log_increment {x : ℝ} (hx : 0<x) :
    x*(log (x+1)-log x) ≤ 1 ∧ 1 ≤ (x+1)*(log (x+1)-log x) := by
  have hy : 0<x+1 := by linarith
  have a := log_le_sub_one_of_pos (div_pos hy hx)
  have b := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at a
  rw [log_div hx.ne' hy.ne'] at b
  have c := mul_le_mul_of_nonneg_left a hx.le
  have d := mul_le_mul_of_nonneg_left b hy.le
  rw [mul_sub x _ 1,mul_div_cancel₀ _ hx.ne'] at c
  rw [mul_sub (x+1) _ 1,mul_div_cancel₀ _ hy.ne'] at d
  constructor <;> linarith

theorem log_fac_est (n : ℕ) (hn : 1≤n) :
    n*log n-n ≤ log n.factorial ∧ log n.factorial ≤ n*log n-n+1+log n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    obtain ⟨a,b⟩ := log_increment hp
    have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) hf.ne',Nat.cast_succ]
    constructor <;> linarith

theorem log2_lower : (1:ℝ)/2 ≤ log 2 := by
  have e := log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at e
  linarith

theorem scale (n : ℕ) (hn : 3≤n) : (overhead n:ℝ) ≤ 62*log n := by
  let d := Nat.log 2 (n+3)
  have hp : (3:ℝ)≤n := by exact_mod_cast hn
  have ha : (2:ℝ)^d ≤ (n:ℝ)+3 := by exact_mod_cast Nat.pow_log_le_self 2 (show n+3≠0 by omega)
  have hb : (2:ℝ)^d ≤ (n:ℝ)^2 := by nlinarith
  have hc := log_le_log (by positivity) hb
  rw [log_pow,log_pow] at hc
  have hd := log_le_log (by norm_num) (show (2:ℝ)≤n by linarith)
  have he := mul_le_mul_of_nonneg_left log2_lower (show (0:ℝ)≤d by positivity)
  change ((19+6*d:ℕ):ℝ) ≤ _
  push_cast at *
  linarith [log2_lower]

theorem fac_drop (n r : ℕ) (hn : 0<n) :
    n.factorial ≤ (n-r).factorial * n^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply ih.trans
    rw [pow_succ',← mul_assoc]
    apply Nat.mul_le_mul_right
    by_cases h : r<n
    · rw [show n-r=n-(r+1)+1 by omega,Nat.factorial_succ,mul_comm (n-(r+1)+1)]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [Nat.sub_eq_zero_of_le (by omega : n≤r),Nat.sub_eq_zero_of_le (by omega : n≤r+1)]
      simp;omega

end BinaryRange
