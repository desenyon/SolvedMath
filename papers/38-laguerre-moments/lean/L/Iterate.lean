module
public import L.Packet
@[expose] public section
noncomputable section
namespace Lag
open Real Set MeasureTheory

variable {μ : Measure Packet} [IsFiniteMeasure μ]

theorem Joint.transfer (h : Joint μ) (m k : ℕ) {d a y : ℝ}
    (hd : d^2=1) (ha : m < a-2) (hy : 0 ≤ y) :
    (∫ p, mix m d (jointRate a p) (jointRadius y p) k ∂μ.prod angles) =
      2*π * mix (m+2) d a y k := by
  have hi := joint_int (μ:=μ) m k hd ha y
  unfold mix
  rw [integral_integral_swap hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae,ae_restrict_mem measurableSet_Ioi] with t ht ht'
  simp only [Function.uncurry_apply_pair] at ht
  rw [integral_prod _ ht]
  simp only [joint_inner m k d a t hy]
  rw [integral_const_mul,←h d hd k t ht',mode,mode,pow_add]
  ring

theorem Joint.mixed (h : Joint μ) {d : ℝ} (hd : d^2=1) (m : ℕ)
    {a y : ℝ} (ha : m < a) (hy : 0 ≤ y) : Admissible (mix m d a y) := by
  induction m using Nat.twoStepInduction generalizing a y with
  | zero => exact mix_zero d y (by simpa using ha)
  | one => exact mix_one hd (by simpa using ha) hy
  | more m ih _ =>
    have ht : (m:ℝ) < a-2 := by push_cast at ha; linarith
    have hi := admissible_integral (μ:=μ.prod angles)
      (fun p => mix m d (jointRate a p) (jointRadius y p))
      (fun k => (joint_int m k hd ht y).integral_prod_left)
      (fun p => ih (ht.trans_le (rate_min a p)) (radius_nonneg y p))
    convert hi.scalar (2*π)⁻¹ (by positivity) using 1
    ext k
    rw [h.transfer m k hd ht hy,inv_mul_cancel_left₀ (by positivity)]

end Lag
