module
public import L.Truncate
public import L.Lens
@[expose] public section
noncomputable section
namespace Lag.Layers
open Complex Set Filter Topology

theorem kernel_sum (z : ℂ) :
    HasSum (fun n : ℕ => z^(2*n)/↑(2*n+1).factorial) (kernelZ z) := by
  by_cases h : z = 0
  · subst z
    rw [kernelZ_zero]
    refine (hasSum_ite_eq 0 (1:ℂ)).congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    simp [hn,zero_pow (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn)]
  rw [kernelZ_eq h]
  refine ((hasSum_sinh z).div_const z).congr_fun fun n => ?_
  rw [pow_succ,mul_div_right_comm,mul_div_cancel_right₀ _ h]

theorem parity_even (n : ℕ) : parity (2*n) = true := by simp [parity]
theorem parity_odd (n : ℕ) : parity (2*n+1) = false := by
  simp [parity,Nat.add_mod]
theorem parity_next (i : ℕ) : parity (i+1) = !parity i := by
  unfold parity
  by_cases h : i%2=0
  · simp [h,show (i+1)%2=1 by omega]
  simp [h,show (i+1)%2=0 by omega]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure Read (a : Data E) (ev : Bool → E →L[ℝ] ℂ) (z u v w : ℂ) : Prop where
  even : ∀ n, ev true (coef (2*n) a) = u + unit (2*n)*v
  odd : ∀ n, ev false (coef (2*n+1) a) = w
  step : ∀ i y, ev (parity i) (move i a y) = z * ev (parity (i+1)) y

namespace Read
variable {a : Data E} {ev : Bool → E →L[ℝ] ℂ} {z u v w : ℂ}
  (h : Read a ev z u v w)
include h

omit [CompleteSpace E] in
theorem at_term (i n : ℕ) : ev (parity i) (term i n a) =
    z^n * ↑i.factorial / ↑(i+n).factorial * ev (parity (i+n)) (coef (i+n) a) := by
  induction n generalizing i with
  | zero => simp [term,div_self (show (i.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i)]
  | succ n ih =>
    rw [term,map_smul,Complex.real_smul,h.step,ih,unit,Nat.factorial_succ i,
      show i+1+n=i+n.succ by omega,pow_succ]
    push_cast
    have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp

omit [CompleteSpace E] in
theorem at_start (n : ℕ) : ev true (term 0 n a) =
    z^n / ↑n.factorial * ev (parity n) (coef n a) := by
  simpa only [Nat.factorial_zero,Nat.cast_one,mul_one,zero_add,show parity 0 = true by decide] using h.at_term 0 n

theorem result : ev true (solution 0 a) = u*cosh z + v*kernelZ z + w*sinh z := by
  apply ((ev true).hasSum (term_sum a 0)).unique
  apply HasSum.even_add_odd
  · refine (((hasSum_cosh z).mul_left u).add ((kernel_sum z).mul_left v)).congr_fun fun n => ?_
    rw [h.at_start,parity_even,h.even,unit,Nat.factorial_succ]
    push_cast
    rw [mul_comm ((2:ℂ)*n+1)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine ((hasSum_sinh z).mul_left w).congr_fun fun n => ?_
  rw [h.at_start,parity_odd,h.odd,mul_comm]
end Read
end Lag.Layers
