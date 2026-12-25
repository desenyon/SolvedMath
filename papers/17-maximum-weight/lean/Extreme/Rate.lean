module
public import Extreme.Finite

@[expose] public section
noncomputable section
namespace Extreme
open Filter Real Topology

theorem loss : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem block {c : ℝ} (hc : c < log 2) :
    ∃ k : ℕ, 0 < k ∧ c*(2*k) < log k.centralBinom := by
  have h := loss.eventually_lt_const (by linarith : 0 < 2*(log 2 - c))
  obtain ⟨k,hk,hc'⟩ := ((eventually_ge_atTop 4).and h).exists
  have hk' : 0 < k := by omega
  have hp : 0 < k.centralBinom := Nat.centralBinom_pos _
  have he : (4:ℝ)^k < (k:ℝ)*k.centralBinom := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom k hk
  have hl := Real.log_lt_log (by positivity) he
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<k)] at hc'
  norm_num at hl
  exact ⟨k,hk',by linarith⟩

theorem loglog_lower {n k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (hn : m*(2*k)+k.centralBinom+2 ≤ n) :
    (m:ℝ)*log k.centralBinom + log (log 2/2) ≤ log (log (W n)) := by
  let B := k.centralBinom
  have hb : 2 ≤ B := Nat.two_le_centralBinom _ hk
  have hw : 1 ≤ (W n:ℝ) := by exact_mod_cast pos n
  have ht : (2:ℝ)^(B^m) ≤ 4*(W n:ℝ) := by linarith [finite_lower hk hn]
  have he := Real.log_le_log (by positivity) ht
  have hw' : 0 < (W n:ℝ) := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow,Real.log_mul (by norm_num) hw'.ne',
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_pow] at he
  norm_num at he
  have h4 : 4 ≤ B^m := (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) hm)
  have h4' : 4 ≤ (B:ℝ)^m := by exact_mod_cast h4
  have hp : 0 < (B:ℝ)^m := by linarith
  have hh : (B:ℝ)^m * (log 2/2) ≤ log (W n) := by nlinarith
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at hl
  exact hl

theorem loglog_upper (n : ℕ) (hn : 1 ≤ n) :
    log (log (W n)) ≤ (n:ℝ)*log 2 + log (n:ℝ) + log 2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < (n:ℝ) := by linarith
  have hw : 1 ≤ (W n:ℝ) := by exact_mod_cast pos n
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rcases (log_nonneg hw).eq_or_lt with he|he
  · rw [← he,log_zero]
    have := log_nonneg h1
    positivity
  have hu : log (W n) ≤ (2:ℝ)^n * n * 2 := by
    refine (upper_log n).trans ?_
    calc
      _ ≤ ((2:ℝ)^n+1) * n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_of_le_one_right hn'.le (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      _ ≤ _ := by nlinarith
  have hl := Real.log_le_log he hu
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) hn'.ne',
    Real.log_pow] at hl
  exact hl

end Extreme
