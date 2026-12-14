import Frontiers.Kernel
/-! The circular moment needed for the binary one-site bound. -/
noncomputable section
namespace Ice
open Torus Finset Real AddCircle MeasureTheory
open scoped ComplexConjugate

def chord (v : ℂ) (x : T) : ℝ := ‖unitZ x + v‖ ^ 2 / 4
lemma chord_nn (v : ℂ) (x : T) : 0 ≤ chord v x := by unfold chord;positivity
lemma chord_one {v : ℂ} (hv : ‖v‖ = 1) (x : T) : chord v x ≤ 1 := by
  have a := norm_add_le (unitZ x) v
  rw [unit_norm,hv] at a
  unfold chord;nlinarith [norm_nonneg (unitZ x + v)]

lemma unit_power (x : T) (n : ℕ) : unitZ x ^ n = fourier n x := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add];rfl

lemma unit_product {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',h];simp

lemma chord_expand {v : ℂ} (hv : ‖v‖ = 1) (x : T) (n : ℕ) :
    (↑(chord v x ^ n) : ℂ) = (∑ i ∈ range (2*n+1),
      (v ^ (2*n-i) * (↑((2*n).choose i) : ℂ) * (conj v)^n / 4^n) *
        fourier ((i:ℤ) + -(n:ℤ)) x) := by
  have c : (↑(chord v x) : ℂ) = (unitZ x + v)^2 * (conj (unitZ x) * conj v) / 4 := by
    rw [chord,Complex.ofReal_div,Complex.sq_norm,← Complex.mul_conj,map_add]
    push_cast
    have q : conj (unitZ x) + conj v = (unitZ x + v) * (conj (unitZ x) * conj v) := by
      calc
        _ = (v*conj v)*conj (unitZ x) + (unitZ x*conj (unitZ x))*conj v := by
          rw [unit_product hv,unit_product (unit_norm _),one_mul,one_mul]
        _ = _ := by ring
    rw [q];ring
  rw [Complex.ofReal_pow,c,div_pow,mul_pow,← pow_mul,add_pow,mul_pow,sum_mul,sum_div]
  apply sum_congr rfl;intro i _
  rw [fourier_add,fourier_neg,← unit_power,← unit_power,map_pow]
  ring

theorem chord_moment {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) :
    (∫ x : T, chord v x ^ n) = prob (2*n) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [chord_expand hv]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul,orth]
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · rw [if_pos rfl,show 2*n-n = n by omega,prob,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      push_cast
      rw [mul_right_comm (v^n),← mul_pow,unit_product hv,pow_mul]
      norm_num
    intro i _ h;rw [if_neg h,mul_zero]
  intro i _
  exact (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma central_upper (n : ℕ) :
    π * (prob (2*n))^2 ≤ 1/((n:ℝ)+1) + 6/(((n:ℝ)+1)*(n+2)) := by
  have a := mul_le_mul_of_nonneg_right (Wallis.le_W n)
    (show 0 ≤ (prob (2*n))^2 * (2*(n:ℝ)+1) by positivity)
  rw [← mul_assoc (Wallis.W n),wallis_identity,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at a
  have z : π * prob (2*n)^2 ≤ (4*(n:ℝ)+4) / (2*n+1)^2 := by
    rw [le_div_iff₀ (by positivity)];linarith only [a]
  refine z.trans ?_
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
end Ice
