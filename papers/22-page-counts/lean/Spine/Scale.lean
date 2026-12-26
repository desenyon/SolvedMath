module
public import Spine.Necessary

@[expose] public section
namespace Spine
open Real
variable {k d n : ℕ} {b : Bool} {t : ℝ}

theorem power_room (hk : 16 ≤ k) :
    (4:ℝ)^k * k^4 ≤ (k:ℝ)^k := by
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hh : (4:ℝ)^k ≤ (k:ℝ)^(k-4) := by
    calc
      _ ≤ (4:ℝ)^(2*(k-4)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((4:ℝ)^2)^(k-4) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  apply (mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ k^4 by positivity)).trans
  rw [← pow_add,Nat.sub_add_cancel (show 4 ≤ k by omega)]

theorem exp_room (hd : 0 < d) (hl : log d ≤ (k:ℝ)/2) :
    (d:ℝ)^2 ≤ (4:ℝ)^k := by
  have he : exp 1 ≤ 4 := by
    have h := exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  calc
    _ = exp (2*log d) := by rw [two_mul,exp_add,exp_log (by positivity : (0:ℝ)<d),sq]
    _ ≤ exp ((k:ℝ)*1) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le he _

theorem room (hk : 16 ≤ k) (hd : k ≤ d) (hl : log d ≤ (k:ℝ)/2)
    (htu : t ≤ 1/12) (hkt : 1 ≤ t*k)
    (hn : (n:ℝ) ≤ d*(log ((d:ℝ)/k) + 12*t)+1) :
    ((n:ℝ)+1)*(k*d) ≤ t*(k:ℝ)^k := by
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (k:ℝ) ≤ d := by exact_mod_cast hd
  have hh : log ((d:ℝ)/k) ≤ (k:ℝ)/2 := by
    rw [log_div (by linarith) (by linarith)]
    linarith [log_natCast_nonneg k]
  have h₁ : (n:ℝ)+1 ≤ (d:ℝ)*k := by
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left htu (Nat.cast_nonneg d)]
  have ht : 0 < t := by by_contra! ha; nlinarith
  have h₂ : (k:ℝ)^2 ≤ t*k^4 := by
    have he : (1:ℝ) ≤ t*k*k := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ k^2 by positivity)]
  calc
    _ ≤ ((d:ℝ)*k)*(k*d) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (d:ℝ)^2*k^2 := by ring
    _ ≤ (4:ℝ)^k*(t*k^4) := mul_le_mul (exp_room (by omega) hl) h₂ (by positivity) (by positivity)
    _ = t*(4^k*k^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_room hk) ht.le

theorem exponential_miss (hd : 0 < d) :
    miss d n ≤ exp (-(n:ℝ)/d) := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : ((d:ℝ)-1)/d ≤ exp (-1/(d:ℝ)) := by
    rw [sub_div,div_self (by positivity : (d:ℝ)≠0)]
    apply le_trans _ (add_one_le_exp _)
    exact le_of_eq (by ring)
  rw [show -(n:ℝ)/d = n*(-1/(d:ℝ)) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) he _

theorem small_miss (hk : 0 < k) (hd : 0 < d)
    (ht : 0 < t) (htu : t ≤ 1/12)
    (hn : d*(log ((d:ℝ)/k) + 12*t) ≤ (n:ℝ)) :
    miss d n*d ≤ (1-6*t)*k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : -(n:ℝ)/d ≤ -(12*t) + log ((k:ℝ)/d) := by
    rw [← inv_div (d:ℝ) (k:ℝ),log_inv,div_le_iff₀ hd']
    linarith
  apply (mul_le_mul_of_nonneg_right ((exponential_miss hd).trans (exp_le_exp.mpr he)) hd'.le).trans
  rw [exp_add,exp_log (by positivity),mul_assoc,div_mul_cancel₀ _ hd'.ne']
  apply mul_le_mul_of_nonneg_right _ hk'.le
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (12*t)) (show 0 ≤ 1-6*t by linarith)]
