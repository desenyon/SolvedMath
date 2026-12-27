module
public import L.Spectrum

@[expose] public section
noncomputable section
namespace Lag
open Complex Finset
open scoped ComplexConjugate

def spectral (n : ℕ) (z : ℂ) := ave (fun x => ray z x ^ n) / sinh z

theorem spectral_exp (n : ℕ) (z : ℂ) :
    spectral n z = (∑ i ∈ range (n+1), (↑(bin n i ^ 2):ℂ) * exp (2*z)^i)
      /chart z^n / sinh z := by
  rw [spectral,←ave_power]
  simp only [factor_ray,mul_pow,div_eq_inv_mul,ave_mul]
  ring

theorem exp_odd (k : ℕ) (z : ℂ) :
    exp ((2*k+1)*z) = exp (2*z)^k * exp z := by
  rw [←exp_nat_mul,←exp_add]
  congr 1
  ring

theorem trace_exp_pos (k n : ℕ) :
    traceArc (fun z => exp ((2*k+1)*z) * spectral n z) = central k n := by
  let f := fun i z => (↑(bin n i ^ 2):ℂ) * binPole (k+i) n z
  have e (z) : exp ((2*k+1)*z) * spectral n z =
      ∑ i ∈ range (n+1), f i z := by
    rw [exp_odd,spectral_exp,sum_div,sum_div,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f binPole
    rw [pow_add,chart_sinh,show exp (2*z) = exp z * exp z by rw [two_mul,exp_add]]
    have h := exp_ne_zero z
    by_cases hs : sinh z = 0
    · simp [hs]
    field_simp
  simp_rw [e]
  rw [trace_sum _ f (fun i _ => continuousOn_const.mul (binPole_ct (k+i) n))]
  simp only [f,trace_mul,trace_binPole,central]

end Lag
