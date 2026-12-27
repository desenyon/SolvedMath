module
public import L.Angle
public import L.Bessel
@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory
open scoped ComplexConjugate

def mean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..2*π, f x) / (2*π)

theorem mean_cast (f : ℝ → ℝ) :
    ave (fun x => (f x:ℂ)) = (mean f:ℂ) := by
  unfold ave mean
  rw [intervalIntegral.integral_ofReal]
  push_cast
  rfl

def merge (a b x : ℝ) := ‖(a:ℂ)*ang x+b‖^2

@[fun_prop] theorem merge_ct (a b : ℝ) : Continuous (merge a b) := by unfold merge;fun_prop

theorem merge_sq (n : ℕ) (a b x : ℝ) :
    (↑(merge a b x)^n : ℂ) = ((a:ℂ)*ang x+b)^n * ((a:ℂ)*conj (ang x)+b)^n := by
  rw [merge,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,←mul_pow]
  simp

theorem avg_pair (n : ℕ) (a b : ℝ) :
    mean (fun x => merge a b x ^ n) =
      ∑ i ∈ range (n+1), (a^i*b^(n-i)*bin n i)^2 := by
  let s := range (n+1)
  let r := fun i => a^i*b^(n-i)*bin n i
  let f := fun i j x => (↑(r i):ℂ)*↑(r j)*(ang x^i * conj (ang x)^j)
  have e (x : ℝ) : (↑(merge a b x ^ n):ℂ) = ∑ i ∈ s, ∑ j ∈ s, f i j x := by
    rw [Complex.ofReal_pow,merge_sq,add_pow,add_pow,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f r bin
    push_cast
    rw [mul_pow,mul_pow]
    ring
  have hc (i j) : Continuous (f i j) := by unfold f;fun_prop
  apply Complex.ofReal_injective
  rw [←mean_cast]
  simp_rw [e]
  rw [ave_sum s (fun i x => ∑ j ∈ s, f i j x)
    (fun _ _ => continuous_finsetSum _ fun _ _ => hc _ _),Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ave_sum s (f i) (fun _ _ => hc _ _)]
  simp only [f,ave_mul,ave_orth,mul_ite,mul_one,mul_zero,sum_ite_eq]
  rw [ite_eq_left (show i ∈ s from hi),Complex.ofReal_pow,sq]

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) :
    mean (fun x => a*f x) = a*mean f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem bt_merge (n : ℕ) (a b z : ℝ) :
    mean (fun x => bt (z * merge a b x) n) =
      ∑ i ∈ range (n+1), bt (z*a^2) i * bt (z*b^2) (n-i) := by
  simp_rw [bt,mul_pow,show ∀ x : ℝ, z^n*x/fac n^2 = z^n/fac n^2*x by intro x;ring]
  rw [mean_mul,avg_pair,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hf := fp n
  have ha := fp i
  have hb := fp (n-i)
  field_simp
  rw [←bin_fac h,show z^n = z^i * z^(n-i) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring
end Lag
