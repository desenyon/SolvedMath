module
public import M.Ratio
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Transposition
open Real

def center (n : ℕ) : ℝ := log n - log (log (log n))
def offset : ℝ := 11 + log 88

theorem upper_scale {n : ℕ} (h : 44 ≤ log (log n)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 10 * exp (22*k) ≤ rate n k ∧
      rate n k ≤ center n + offset := by
  let k := ⌊log (log n)/44⌋₊
  have hl : 0 < log n := by
    by_contra! he
    have h₁ : n ≠ 0 := by rintro rfl; norm_num at h
    have h₂ : 0 ≤ log n := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₁)
    rw [le_antisymm he h₂,log_zero] at h
    norm_num at h
  have hn : (0:ℝ) < n := by
    by_contra! he
    rw [le_antisymm he (Nat.cast_nonneg _),log_zero] at hl
    exact lt_irrefl _ hl
  have hk : 1 ≤ k := (Nat.le_floor (by push_cast; linarith : ((1:ℕ):ℝ) ≤ log (log n)/44))
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' := zero_lt_one.trans_le ht
  have hu : 44*k ≤ log (log n) := by
    have a : (k:ℝ) ≤ log (log n)/44 := Nat.floor_le (by linarith)
    linarith
  have hd : log (log n) ≤ 88*k := by
    have a : log (log n)/44 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hkn : (k:ℝ) ≤ n := by linarith [log_le_sub_one_of_pos hl,log_le_sub_one_of_pos hn]
  refine ⟨k,hk,by exact_mod_cast hkn,?_,?_⟩
  · have a := exp_le_exp.mpr hu
    rw [exp_log hl,show (44:ℝ)*k = 22*k+22*k by ring,exp_add] at a
    have b := add_one_le_exp (22*(k:ℝ))
    have c := log_le_sub_one_of_pos ht'
    unfold rate
    linarith only [a,b,c,ht,mul_le_mul_of_nonneg_right
      (show 11 ≤ exp (22*k) by linarith) (exp_pos (22*k)).le]
  · have a := log_le_log (by linarith) hd
    rw [log_mul (by norm_num) ht'.ne'] at a
    unfold rate center offset
    linarith

theorem upper {n : ℕ} (h : 44 ≤ log (log n)) {x : ℝ} (hx : x ∈ complexScores n) :
    x ≤ center n + offset := by
  obtain ⟨_,a,b,c,d⟩ := upper_scale h
  exact (matrix_bound a b c hx).trans d

end Transposition
