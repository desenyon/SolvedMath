module
public import L.Flags

@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory Set

def laguerre (k : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (k+1), bin k j * (-x)^j / fac j
def scaledTerm (k : ℕ) (q : ℝ) (j : Fin (k+1)) := mag k q j / fac j.val
def amplitude (m k : ℕ) (q : ℝ) (z : Copies m k) := ∏ i, scaledTerm k q (z i)

theorem lag_poly (m k : ℕ) (q s : ℝ) :
    laguerre k (-(q*s))^m = ∑ z, amplitude m k q z * s^tot m k z := by
  have e : laguerre k (-(q*s)) = ∑ j : Fin (k+1), scaledTerm k q j * s^j.val := by
    rw [laguerre,Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_neg,mul_pow,scaledTerm,mag]
    ring
  rw [e,show (∑ j : Fin (k+1), scaledTerm k q j * s^j.val)^m =
      ∏ _ : Fin m, ∑ j : Fin (k+1), scaledTerm k q j * s^j.val by simp,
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

theorem lag_expanded (m k : ℕ) (q : ℝ) :
    IntegrableOn (fun x => exp (-x)*laguerre k (-(q*x))^m) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), exp (-x)*laguerre k (-(q*x))^m) =
    ∑ z, amplitude m k q z * fac (tot m k z) := by
  let g := fun (z : Copies m k) x => amplitude m k q z * (exp (-x)*x^tot m k z)
  have e (x) : exp (-x) * laguerre k (-(q*x))^m = ∑ z, g z x := by
    rw [lag_poly,mul_sum]
    exact sum_congr rfl fun z _ => by unfold g;ring
  have hi (z) : Integrable (g z) (volume.restrict (Ioi 0)) :=
    (exp_int (tot m k z)).integrable.const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [g,integral_const_mul,exp_fac]

theorem mag_eq (k : ℕ) (q : ℝ) (j : Fin (k+1)) :
    fac (k-j.val) * mag k 1 j * mag k q j = scaledTerm k q j * fac k := by
  have h := (fp j.val).ne'
  unfold scaledTerm
  rw [mag,one_pow,one_mul,←bin_fac (Nat.le_of_lt_succ j.isLt)]
  field_simp

theorem pate_integral (m k : ℕ) (q : ℝ) :
    pate (shifted m 1 q) k = ∫ x in Ioi (0:ℝ), exp (-x)*laguerre k (-(q*x))^m := by
  rw [pate,transpose_factors,←paired_shift,
    paired_diag _ _ univ (idxs m k) _ (lf_all m k 1) _ (lf_all m k q) (idxs_inj m k).injOn,
    (lag_expanded m k q).2,Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [idxs_weight,mags,mags, mul_assoc, mul_assoc,←prod_mul_distrib,←prod_mul_distrib]
  simp only [←mul_assoc,mag_eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  unfold amplitude
  have h := (fp k).ne'
  field_simp
end Lag
