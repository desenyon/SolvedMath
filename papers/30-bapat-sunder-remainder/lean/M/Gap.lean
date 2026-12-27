module
public import M.Scale

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real

def gap (j : ℕ) : ℝ := √(↑(j+1):ℝ) - √j
def limitD (n : ℕ) : ℝ := (5 + log n)/4
def potential (j : ℕ) : ℝ := (log j - 1/j)/4

theorem gap_step {j : ℕ} (hj : 1 ≤ j) :
    gap j ^2 ≤ potential (j+1) - potential j := by
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have h := log_le_sub_one_of_pos (show 0 < (j:ℝ)/(j+1) by positivity)
  rw [log_div jp.ne' (by positivity)] at h
  have r : √(j:ℝ) ≤ √(j+1:ℝ) := sqrt_le_sqrt (by linarith)
  have a : (√((j:ℝ)+1) - √j)*(2*√j) ≤ 1 := by
    nlinarith [sq_sqrt jp.le,sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity),
      sq_nonneg (√((j:ℝ)+1) - √j)]
  have b := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr r) (by positivity)) a 2
  rw [mul_pow,mul_pow,sq_sqrt jp.le] at b
  calc
    _ ≤ 1/(4*(j:ℝ)) := by
      unfold gap
      push_cast
      rw [le_div_iff₀ (by positivity)]
      linarith only [b]
    _ ≤ _ := by
      unfold potential
      push_cast
      have e : (j:ℝ)/(j+1)-1 = -1/(j+1:ℝ) := by field_simp; ring
      rw [e] at h
      simp only [div_eq_mul_inv,mul_inv_rev] at h ⊢
      linarith only [h]

theorem gap_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ range n, gap j ^2 ≤ limitD n := by
  rw [sum_range_eq_add_Ico _ hn]
  have h := sum_le_sum (s:=Ico 1 n) (fun j hj => gap_step (mem_Ico.mp hj).1)
  rw [sum_Ico_sub potential hn] at h
  refine le_trans (add_le_add le_rfl h) ?_
  unfold potential gap limitD
  simp only [zero_add,Nat.cast_one,Nat.cast_zero,log_one,sqrt_zero,sqrt_one,sub_zero,one_pow]
  linarith [show 0 ≤ 1/(n:ℝ) by positivity]

theorem gap_telescope (n : ℕ) (y : ℕ → ℝ) (hn : y n = 0) :
    ∑ j ∈ range n, (y j - y (j+1)) * √(↑(j+1):ℝ) = ∑ j ∈ range n, y j * gap j := by
  have h := sum_range_sub (fun j => y j * √j) n
  simp only [hn,zero_mul,Nat.cast_zero,sqrt_zero,mul_zero,sub_zero] at h
  rw [←sub_eq_zero,←sum_sub_distrib,←neg_eq_zero,←sum_neg_distrib]
  refine Eq.trans (sum_congr rfl ?_) h
  intro j _
  unfold gap
  ring

end Remainder
