module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset

def g (k : ℕ) : ℝ := if k = 0 then -1 else log k.factorial / k
def delta (k : ℕ) := g k - g (k-1)
@[simp] theorem g_zero : g 0 = -1 := by simp [g]
@[simp] theorem g_one : g 1 = 0 := by simp [g]
@[simp] theorem delta_one : delta 1 = 1 := by simp [delta]

theorem g_fac (k : ℕ) : (k:ℝ) * g k = log k.factorial := by
  by_cases hk : k = 0
  · simp [hk]
  rw [g,ite_eq_right hk,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

theorem g_step (k : ℕ) : ((k:ℝ)+1) * g (k+1) = k * g k + log (k+1:ℝ) := by
  rw [← Nat.cast_add_one,g_fac,g_fac,Nat.factorial_succ,Nat.cast_mul,log_mul]
  · simp [add_comm]
  · positivity
  · exact_mod_cast (Nat.factorial_pos k).ne'

theorem g_delta (k : ℕ) (hk : 1 ≤ k) :
    g k + k * delta k = log k + delta k := by
  obtain _|k := k
  · omega
  simp only [delta,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linarith [g_step k]

theorem log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem delta_cap (k : ℕ) : k * delta k ≤ (1:ℝ) := by
  have h (n : ℕ) : log (n+1:ℝ) - 1 ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have ha := (le_div_iff₀' (show (0:ℝ)<n+1 by positivity)).mp
        (log_ratio (show (0:ℝ)<n+1+1 by positivity) (show (0:ℝ)<n+1 by positivity))
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
      rw [g_step]
      linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) n)]
  obtain _|n := k
  · simp
  simp only [delta,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linarith [g_step n,h n]

theorem g_mean (k : ℕ) (hk : 1 ≤ k) : g k ≤ log (k+1:ℝ) - log 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    have h₁ := log_ratio (show (0:ℝ)<2*(n+1) by positivity)
      (show (0:ℝ)<n+1+1 by positivity)
    rw [log_mul (by norm_num) (by positivity)] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (log_ratio (show (0:ℝ)<n+1 by positivity)
      (show (0:ℝ)<n+1+1 by positivity)) (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_div_assoc] at h₂
    have ht : (2*((n:ℝ)+1)-(n+1+1))/(n+1+1) +
        n * ((n+1:ℝ)-(n+1+1))/(n+1+1) = 0 := by rw [← add_div]; ring_nf
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
    rw [g_step]
    linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) n)]

theorem delta_lower (k : ℕ) (hk : 1 ≤ k) : (2:ℝ)/(3*k) ≤ delta k := by
  obtain _|n := k
  · omega
  rcases n with _|n
  · norm_num
  have hm := g_mean (n+1) (by omega)
  rw [div_le_iff₀ (by positivity)]
  simp only [delta,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at *
  have hs := g_step (n+1)
  push_cast at hs
  linarith [log_two_gt_d9]

theorem trap {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x-x⁻¹)/2 := by
  let f (y : ℝ) := (y-y⁻¹)/2 - log y
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f ((1 - -1 / y^2)/2 - y⁻¹) y := by
    exact (((hasDerivAt_id' y).sub
      ((hasDerivAt_id' y).inv hy.ne')).div_const 2).sub (hasDerivAt_log hy.ne')
  have hm : MonotoneOn f (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => (1 - -1/y^2)/2 - y⁻¹)
      (convex_Ioi _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
    · intro y hy
      have hy' : 0 < y := interior_subset hy
      field_simp
      nlinarith [sq_nonneg (y-1)]
  have ht := hm (show 1 ∈ Set.Ioi (0:ℝ) by exact zero_lt_one)
    (show x ∈ Set.Ioi (0:ℝ) from lt_of_lt_of_le zero_lt_one hx) hx
  simpa [f,sub_nonneg] using ht

theorem trap_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (1/x + 1/(x+1))/2 := by
  rw [← log_div (by positivity) hx.ne']
  apply (trap ((one_le_div hx).mpr (by linarith : x ≤ x+1))).trans
  rw [inv_div]
  apply le_of_eq
  field_simp
  ring

theorem exp_quad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
  have hp : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hx) hp,
    sq_nonneg (x^2)]

theorem delta_error (k : ℕ) (hk : 1 ≤ k) :
    log (k+1:ℝ) - log k - (1 - exp (-delta k)) ≤ 1/(2*(k+2:ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht := trap_step hk'
  rcases eq_or_ne k 1 with h|h
  · subst k
    have he : exp (-1) ≤ 2/5 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [exp_one_gt_d9]
    norm_num at ht ⊢
    linarith
  rcases eq_or_ne k 2 with h2|h2
  · subst k
    have he : exp (-delta 2) ≤ 17/24 := by
      have hb : exp (-delta 2) ^ 2 = 1/2 := by
        rw [← exp_nat_mul]
        norm_num [delta,g,Nat.factorial]
        rw [show -(2 * (log 2 / 2)) = -log 2 by ring,exp_neg,exp_log (by norm_num)]
        norm_num
      nlinarith
    norm_num at ht he ⊢
    linarith
  have hb : (3:ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  have he := (exp_le_exp.mpr (neg_le_neg (delta_lower k hk))).trans
    (exp_quad (by positivity))
  apply (sub_le_sub ht (sub_le_sub_left he 1)).trans
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)-3)]

end Mixed
