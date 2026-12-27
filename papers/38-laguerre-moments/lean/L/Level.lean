module
public import L.Slice
@[expose] public section
noncomputable section
namespace Lag
open Complex Set

def scaleZ (z : ℂ) := 2*exp z / slopeExp 2 z

theorem scaleZ_diff : DifferentiableOn ℂ scaleZ disc :=
  (show DifferentiableOn ℂ (fun z => 2 * exp z) disc by fun_prop).div
    slope_two_diff.differentiableOn (fun _ h => slope_two_ne h)

theorem scaleZ_zero : scaleZ 0 = 1 := by
  rw [scaleZ,slopeExp,dslope_same,
    (((hasDerivAt_id' (0:ℂ)).const_mul (↑(2:ℝ):ℂ)).cexp).deriv]
  norm_num

theorem scaleZ_eq {z : ℂ} (hz : z ≠ 0) : scaleZ z = z/sinh z := by
  rw [scaleZ,slopeExp_eq _ hz,ofReal_ofNat,←chart,chart_sinh,div_div_eq_mul_div,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (exp_ne_zero z))]

def offset (x : ℝ) := dslope (fun z => scaleZ z * (cosh z - Real.cos x)) 0

theorem offset_diff (x : ℝ) : DifferentiableOn ℂ (offset x) disc := by
  rw [offset,differentiableOn_dslope disc_mem]
  apply scaleZ_diff.mul
  unfold cosh
  fun_prop

theorem offset_eq (x : ℝ) {z : ℂ} (hz : z ≠ 0) :
    offset x z = level z x (edge x) := by
  rw [offset,dslope_of_ne _ hz,slope_def_field,scaleZ_zero,cosh_zero,scaleZ_eq hz,
    level,edge,ray]
  push_cast
  rw [sub_zero,one_mul]
  field_simp

theorem slice_edge (b j : ℕ) (x : ℝ) : slice b (j+1) x (edge x) = 0 := by
  let f := fun z : ℂ => z^j * scaleZ z * offset x z ^ b
  have hd : DifferentiableOn ℂ f disc :=
    ((differentiableOn_id.pow _).mul scaleZ_diff).mul ((offset_diff x).pow _)
  have hr (t : ℝ) (ht : t ≠ 0) (_ : t ∈ Icc (-1) 1) : (f t).im = 0 := by
    unfold f
    rw [scaleZ_eq (ofReal_ne_zero.mpr ht),offset_eq _ (ofReal_ne_zero.mpr ht),level,ray]
    have e : (t:ℂ)^j * (t / sinh t) *
        (((cosh t - Real.cos x) / sinh t - edge x / (2*t)) ^ b) =
        ↑(t^j * (t / Real.sinh t) *
          (((Real.cosh t - Real.cos x) / Real.sinh t - edge x / (2*t)) ^ b)) := by
      push_cast
      rfl
    rw [e,ofReal_im]
  rw [slice,←trace_null hd hr]
  apply trace_congr
  intro u _
  unfold f
  rw [scaleZ_eq (ang_ne u),offset_eq _ (ang_ne u),pow_succ]
  ring

end Lag
