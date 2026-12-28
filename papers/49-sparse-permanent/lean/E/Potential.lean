module
public import E.Step

@[expose] public section
noncomputable section
namespace Expo
open Real
open scoped Classical

def pot (t N : ℝ) (k : ℕ) :=
  (8192*(1 + log N) - 4096*log ((k:ℝ)+1) - 512*t*k) / t

theorem pot_floor {t N : ℝ} {k : ℕ} (p : 0 < t) (u : 1 ≤ N) (s : (k:ℝ)+1 ≤ N)
    (d : t*k ≤ log N + 1) :
    128*(1+log N) ≤ t*pot t N k := by
  have g := log_le_log (show 0 < (k:ℝ)+1 by positivity) s
  rw [pot,mul_div_cancel₀ _ p.ne']
  linarith [log_nonneg u]

theorem pot_shift {t N : ℝ} (p : 0 < t) (k : ℕ) :
    4 ≤ gap t k * (pot t N k - pot t N (k+1)) := by
  have h : 1 ≤ ((k:ℝ)+2) * (log ((k:ℝ)+2) - log ((k:ℝ)+1)) := by
    have a : 0 < (k:ℝ)+1 := by positivity
    have b : 0 < (k:ℝ)+2 := by positivity
    have c := log_le_sub_one_of_pos (div_pos a b)
    rw [log_div a.ne' b.ne'] at c
    have e := mul_le_mul_of_nonneg_left c b.le
    rw [mul_sub _ (_ / _),mul_div_cancel₀ _ b.ne'] at e
    linarith
  unfold pot gap damp
  rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1=k+2 by ring]
  split
  · rename_i e
    subst k
    norm_num at h ⊢
    field_simp
    linarith
  rename_i e
  have a : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero e
  have b := mul_le_mul_of_nonneg_right (show (k:ℝ)+2 ≤ 3*k by linarith)
    (sub_nonneg.mpr (log_le_log (show 0 < (k:ℝ)+1 by positivity) (show (k:ℝ)+1 ≤ k+2 by linarith)))
  have c := mul_le_mul_of_nonneg_left a p.le
  field_simp
  linarith

theorem residual {n t N : ℝ} (p : 0 < n) (b : n ≤ N) (l : 128*(1+log N) ≤ t*n)
    (u : 1 ≤ N) : remErr t n ≤ 1/n := by
  have e : log n ≤ t*n/8 := by linarith [log_le_log p b,log_nonneg u]
  rw [remErr,exp_neg,← one_div]
  exact one_div_le_one_div_of_le p (by rw [← log_le_iff_le_exp p];exact e)

theorem pot_step {F : Type} (M : Mix F) {N n : ℝ} (u : 1 ≤ N) (hn : 2 ≤ n)
    (s : n ≤ N) (k : ℕ) (a : 128*(1+log N) ≤ M.t * pot M.t N k)
    (b : pot M.t N k ≤ n) :
    step M.t k n (pot M.t N k/(n-1)) (pot M.t N (k+1)/n) ≤ pot M.t N k / n := by
  have p : 0 < n := by linarith
  have q : 0 < n-1 := by linarith
  have v : n * (pot M.t N k / (n-1)) ≤ pot M.t N k + 2 := by
    field_simp
    linarith
  have w := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (gap_le M k))
  have y := residual p s (a.trans (mul_le_mul_of_nonneg_left b M.pos.le)) u
  apply le_of_mul_le_mul_left _ p
  rw [step,mul_add,mul_add,mul_add,mul_left_comm n (1-gap M.t k),
    mul_left_comm n (gap M.t k),mul_div_cancel₀ _ p.ne',mul_one_div_cancel p.ne',
    mul_div_cancel₀ _ p.ne']
  have r := mul_le_mul_of_nonneg_left y p.le
  rw [mul_one_div_cancel p.ne'] at r
  linarith only [w,r,pot_shift (N:=N) M.pos k,gap_pos M k]
