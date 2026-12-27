module
public import L.Translate
public import L.Weight

@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory Set

theorem transform (k : ℕ) (r z : ℝ) (hr : 0 < 1+r) :
    (∫ t in Ioi 0, exp (-t) * laguerre k (-(r*t)) * bes (z*t)) =
    exp z * ((1+r)^k * laguerre k (-(z*r/(1+r)))) := by
  let f := fun (j : ℕ) (t : ℝ) => bin k j * r^j * (exp (-t)*t^j/fac j * bes (z*t))
  have hf (j) : IntegrableOn (f j) (Ioi 0) := (monomial_int j z).integrable.const_mul _
  have e (t) : exp (-t) * laguerre k (-(r*t)) * bes (z*t) =
      ∑ j ∈ range (k+1), f j t := by
    rw [laguerre,mul_sum,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    unfold f
    rw [neg_neg,mul_pow]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (hf i).integrable),←lag_translate k r z hr,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  unfold f
  rw [integral_const_mul,kernel_series]
  ring

theorem transform_scaled (k : ℕ) (r z : ℝ) {c : ℝ} (hc : 0 < c) (hr : 0 < 1+r/c) :
    (∫ t in Ioi 0, exp (-(c*t)) * laguerre k (-(r*t)) * bes (z*t)) =
    c⁻¹ * (exp (z/c) * ((1+r/c)^k * laguerre k (-(z/c*(r/c)/(1+r/c))))) := by
  rw [←transform k _ _ hr]
  have h := integral_comp_mul_left_Ioi
    (fun t => exp (-t) * laguerre k (-(r/c*t)) * bes (z/c*t)) 0 hc
  simp only [←mul_assoc,div_mul_cancel₀ _ hc.ne',mul_zero,smul_eq_mul] at h
  exact h

theorem plain_scaled (z : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi 0, exp (-(c*t)) * bes (z*t)) = c⁻¹ * exp (z/c) := by
  simpa [laguerre,bin] using transform_scaled 0 0 z hc (by simp)

end Lag
