module
public import S.Sequence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Four
open Finset Real MeasureTheory
open scoped ComplexConjugate
def ang (x : ℝ) := Complex.exp (x*Complex.I)
def ave (f : ℝ → ℂ) := (∫ x in (0:ℝ)..2*π, f x) / (2*π:ℂ)

@[fun_prop] theorem cont_ang : Continuous ang := by unfold ang; fun_prop

theorem twopi : (2*π:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)
theorem ang_ne (x : ℝ) : ang x ≠ 0 := Complex.exp_ne_zero _
theorem ang_conj (x : ℝ) : conj (ang x) = (ang x)⁻¹ := by
  simp [ang,←Complex.exp_conj,Complex.exp_neg]

@[simp] theorem ang_mul (x : ℝ) : ang x * conj (ang x) = 1 := by
  rw [ang_conj,mul_inv_cancel₀ (ang_ne x)]

theorem ave_sum {J : Type} (s : Finset J) (g : J → ℝ → ℂ)
    (h : ∀ j ∈ s, Continuous (g j)) :
    ave (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, ave (g j) := by
  simp only [ave,←sum_div]
  rw [intervalIntegral.integral_finsetSum (fun j hj => (h j hj).intervalIntegrable _ _)]

theorem ave_mul (a : ℂ) (g : ℝ → ℂ) : ave (fun x => a * g x) = a * ave g := by
  rw [ave,intervalIntegral.integral_const_mul,ave,mul_div_assoc]

@[simp] theorem ave_const (a : ℂ) : ave (fun _ => a) = a := by
  rw [ave,intervalIntegral.integral_const]
  simp only [sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [twopi]

theorem ave_orth (i j : ℕ) :
    ave (fun x => ang x ^ i * conj (ang x) ^ j) = if i=j then 1 else 0 := by
  split
  next e => simp_rw [e,←mul_pow,ang_mul,one_pow,ave_const]
  next ne =>
    let c := ((i:ℂ)-j)*Complex.I
    have nz : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast ne)) Complex.I_ne_zero
    have he (x : ℝ) : ang x ^ i * conj (ang x) ^ j = Complex.exp (x*c) := by
      rw [ang_conj,ang,inv_pow,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_neg,
        ←Complex.exp_add]
      congr 1
      unfold c
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*π)
      (f:=fun x : ℝ => Complex.exp (x*c)) (f':=fun x => ang x ^ i * conj (ang x)^j * c)
      (fun x _ => by
        rw [he]
        simpa using! ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const c).cexp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_mul_const,←he,←he] at h
    have hp : ang (2*π)=1 := by simp [ang,Complex.exp_two_pi_mul_I]
    have hz : ang 0=1 := by simp [ang]
    simp only [hp,hz,one_pow,map_one,mul_one,sub_self] at h
    rw [ave,(mul_eq_zero.mp h).resolve_right nz,zero_div]
end Four
