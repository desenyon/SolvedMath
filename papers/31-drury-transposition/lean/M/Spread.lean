module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import M.Series
public import M.Radii

@[expose] public section
noncomputable section
namespace Transposition
open Real Finset MeasureTheory Modulus Polynomial

def variation (p : ℂ → ℂ) (z : ℂ) := p z - p 0
def marked (p : ℂ → ℂ) (z : ℂ) := z * p z

variable {p : ℂ → ℂ}

theorem Poly.cont (h : Poly p) : Continuous p := by
  obtain ⟨n,c,rfl⟩ := h.expand
  unfold series; fun_prop

theorem Poly.var (h : Poly p) : Poly (variation p) := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P-C (p 0),fun z => by simp [variation,hP]⟩

theorem Poly.mark (h : Poly p) : Poly (marked p) := by
  obtain ⟨P,hP⟩ := h
  exact ⟨X*P,fun z => by simp [marked,hP]⟩

theorem Poly.gap (h : Poly p) :
    energy p + energy (variation p) ≤ energy (marked p) := by
  obtain ⟨n,c,rfl⟩ := h.expand
  have e : marked (series n c 0) = series n c 1 := by
    funext z
    rw [marked,series,mul_sum,series]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_zero,pow_succ]; ring
  have d : variation (series n c 0) = series n (fun k => c k - c k * (0:ℂ)^k) 0 := by
    funext z
    rw [variation,series,series,series,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_zero,sub_mul,mul_assoc,←mul_pow,zero_mul]
  rw [e,d,(series_integral _ _ _).2,(series_integral _ _ _).2,
    (series_integral _ _ _).2,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.add_zero,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero]
    rw [Nat.factorial_succ (i+1)]
    push_cast
    have : 0 ≤ (i:ℝ) * ‖c (i+1)‖^2 * (i+1).factorial := by positivity
    linarith only [this]

theorem density_split (h : Poly p) {k : ℝ} (hk : 0 < k) {x y : ℂ}
    (hx : p x = 0) (hd : ‖x‖^2 ≤ 2*‖y‖^2+12*k) :
    ‖p 0‖^2 ≤ exp (3/4*‖y‖^2) *
      (exp (-2*k) * energy p + exp (20*k) * energy (variation p)) := by
  have hp := energy_pos p
  have hv := energy_pos (variation p)
  rw [mul_add,←mul_assoc,←mul_assoc,←exp_add,←exp_add]
  rcases le_total (4*k) (‖y‖^2) with ha|ha
  · have hh := h.point 0
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,exp_zero,mul_one] at hh
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact hh.trans (le_mul_of_one_le_left hp (one_le_exp (by linarith)))
  · have hh := h.var.point x
    rw [variation,hx,zero_sub,norm_neg,mul_comm] at hh
    exact le_add_of_nonneg_of_le (by positivity)
      (hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hv))

def wide (y : ℂ) := bell ((1/2:ℝ) • y)

theorem wide_integral : (∫ y, wide y) = 4 := by
  have e : (∫ z, bell z) = 1 := by
    simpa using (circular_integral (fun _ => (1:ℝ))).symm
  unfold wide
  rw [Measure.integral_comp_smul volume bell,e,Complex.finrank_real_complex,smul_eq_mul]
  norm_num

theorem wide_int : Integrable wide := by
  by_contra h
  have a := wide_integral
  rw [integral_undef h] at a
  norm_num at a

theorem wide_eq (z : ℂ) : bell z * exp (3/4*‖z‖^2) = wide z := by
  unfold wide bell
  rw [div_mul_eq_mul_div,←exp_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  congr 2
  ring

end Transposition
