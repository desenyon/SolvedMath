module
public import S.Flags
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace Four
open Finset Real MeasureTheory Set

def laguerre (k : ℕ) (x : ℝ) := ∑ j ∈ range (k+1), bin k j * (-x)^j / fac j
def scaledTerm (k : ℕ) (j : Fin (k+1)) :=
  mag k (-1/4) j / fac j.val
def amplitude (k : ℕ) (z : Copies k) := ∏ i, scaledTerm k (z i)

theorem lag_four (k : ℕ) (s : ℝ) :
    laguerre k (s/4)^4 = ∑ z, amplitude k z * s^tot k z := by
  have e : laguerre k (s/4) = ∑ j : Fin (k+1), scaledTerm k j * s^j.val := by
    rw [laguerre,Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [show -(s/4) = (-1/4)*s by ring,mul_pow,scaledTerm,mag]
    ring
  rw [e,show (∑ j : Fin (k+1), scaledTerm k j * s^j.val)^4 =
      ∏ _ : Fin 4, ∑ j : Fin (k+1), scaledTerm k j * s^j.val by simp,
    Fintype.prod_sum (κ:=fun _ => Fin (k+1))]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  rfl

theorem exp_int (n : ℕ) : IntegrableOn (fun x => exp (-x)*x^n) (Ioi (0:ℝ)) := by
  simpa only [add_sub_cancel_right,rpow_natCast] using
    GammaIntegral_convergent (by positivity : 0 < (n:ℝ)+1)

theorem exp_fac (n : ℕ) : (∫ x in Ioi (0:ℝ), exp (-x)*x^n) = fac n := by
  rw [fac,←Gamma_nat_eq_factorial,Gamma_eq_integral (by positivity),add_sub_cancel_right]
  simp only [rpow_natCast]

theorem lag_expanded (k : ℕ) :
    IntegrableOn (fun x => exp (-x)*laguerre k (x/4)^4) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), exp (-x)*laguerre k (x/4)^4) =
    ∑ z, amplitude k z * fac (tot k z) := by
  let g := fun (z : Copies k) x => amplitude k z * (exp (-x)*x^tot k z)
  have e (x) : exp (-x) * laguerre k (x/4)^4 = ∑ z, g z x := by
    rw [lag_four,mul_sum]
    exact sum_congr rfl fun z _ => by unfold g;ring
  have hi (z) : Integrable (g z) (volume.restrict (Ioi 0)) :=
    (exp_int (tot k z)).integrable.const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [g,integral_const_mul,exp_fac]
end Four
