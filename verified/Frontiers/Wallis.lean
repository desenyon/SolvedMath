import Mathlib.Data.Real.Pi.Wallis
import Frontiers.Orientation
/-! A sharp one-sided estimate for the central binomial probability,
with explicit logarithmic error, via the Wallis integral bounds. -/
noncomputable section
namespace Ice
open Real Finset

def gaussian (d : ℝ) := √(2 / (π * d))

lemma wallis_identity (n : ℕ) :
    Wallis.W n * (prob (2*n))^2 * (2*(n:ℝ)+1) = 1 := by
  have z := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at z
  have f : ((2*n).factorial : ℝ) = (2*n).choose n * (n.factorial : ℝ) * n.factorial := by
    exact_mod_cast z.symm
  have p : 0 < ((2*n).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
  have q : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Wallis.W_eq_factorial_ratio,prob,Nat.mul_div_cancel_left _ (by decide : 0 < 2),f,
      show 4*n = (2*n)*2 by omega,pow_mul]
  field_simp;ring

theorem central_lower (d : ℕ) (hd : 0 < d) (he : d % 2 = 0) :
    log (gaussian d) - log (prob d) ≤ (1/2:ℝ) / d := by
  obtain ⟨n,rfl⟩ : ∃ n, d = 2*n := ⟨d/2,by omega⟩
  let m : ℝ := ↑(2*n : ℕ)
  have hm : 0 < m := by unfold m;positivity
  have hp := prob_pos (2*n)
  have id : Wallis.W n * prob (2*n)^2 * (m+1) = 1 := by
    simpa [m] using wallis_identity n
  have a : (gaussian m / prob (2*n))^2 ≤ (m+1)/m := by
    rw [div_pow,gaussian,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
    have b := mul_le_mul_of_nonneg_right (Wallis.W_le n)
      (show 0 ≤ prob (2*n)^2 * (m+1) by positivity)
    rw [← mul_assoc,id] at b
    rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm, div_le_iff₀ pi_pos]
    nlinarith only [b]
  have gp : 0 < gaussian m := by unfold gaussian;positivity
  have b := (Real.log_le_log (pow_pos (div_pos gp hp) 2) a).trans
    (log_le_sub_one_of_pos (by positivity))
  rw [log_pow,log_div gp.ne' hp.ne',add_div,div_self hm.ne'] at b
  change log (gaussian m) - log (prob (2*n)) ≤ (1/2:ℝ)/m
  norm_num at b
  rw [div_eq_mul_inv (1/2:ℝ) m]
  linarith
end Ice
