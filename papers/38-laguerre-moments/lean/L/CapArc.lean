module
public import L.Line
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Topology MeasureTheory

def canopy := {z : ℂ | sinh z ≠ 0}
def headTerm (n : ℕ) (s : ℝ) (z : ℂ) (x : ℝ) := level z x s ^ n / sinh z
def headInt (n : ℕ) (s : ℝ) (z : ℂ) :=
  ∫ x in startAngle s..Real.pi, headTerm n s z x
def headPrim (n : ℕ) (s : ℝ) := directInt I (headInt n s)

theorem canopy_open : IsOpen canopy := isOpen_ne_fun continuous_sinh continuous_const
theorem canopy_zero {z : ℂ} (hz : z ∈ canopy) : z ≠ 0 := by
  rintro rfl;exact hz sinh_zero

theorem head_term_ct (n : ℕ) (s : ℝ) :
    ContinuousOn (Function.uncurry (headTerm n s)) (canopy ×ˢ Icc (startAngle s) Real.pi) := by
  unfold Function.uncurry headTerm level ray
  fun_prop (disch:=first | exact fun z h => h.1 | exact fun z h => mul_ne_zero two_ne_zero (canopy_zero h.1))

theorem start_le (s : ℝ) : startAngle s ≤ Real.pi := Real.arccos_le_pi _

theorem head_diff (n : ℕ) (s : ℝ) : DifferentiableOn ℂ (headInt n s) canopy := by
  let D := fun z x => (sinh z * sinh z - (cosh z - (Real.cos x : ℂ)) * cosh z) /
    sinh z ^ 2 - (0*(2*z) - (s:ℂ)*(2*1))/(2*z)^2
  let G := fun z x => (n * level z x s ^ (n-1) * D z x * sinh z -
    level z x s ^ n * cosh z) / sinh z ^ 2
  have hg : ContinuousOn (Function.uncurry G) (canopy ×ˢ Icc (startAngle s) Real.pi) := by
    unfold Function.uncurry G D level ray
    fun_prop (disch:=first
      | exact fun z h => h.1
      | exact fun z h => mul_ne_zero two_ne_zero (canopy_zero h.1)
      | exact fun z h => pow_ne_zero _ (show sinh z.1 ≠ 0 from h.1)
      | exact fun z h => pow_ne_zero _ (mul_ne_zero two_ne_zero (canopy_zero h.1)))
  have hd (z : ℂ) (hz : z ∈ canopy) (x : ℝ) :
      HasDerivAt (fun w => headTerm n s w x) (G z x) z := by
    have hc := (hasDerivAt_cosh z).sub_const (Real.cos x : ℂ)
    have ht := (hasDerivAt_const z (s:ℂ)).div ((hasDerivAt_id' z).const_mul 2)
      (mul_ne_zero two_ne_zero (canopy_zero hz))
    have hl : HasDerivAt (fun w => level w x s) (D z x) z := by
      simpa only [D,level,ray,mul_comm z (2:ℂ),one_mul,mul_one,Pi.div_apply,Pi.sub_apply] using!
        ((hc.div (hasDerivAt_sinh z) hz).sub ht)
    exact (hl.pow n).div (hasDerivAt_sinh z) hz
  intro z hz
  exact (param_deriv (start_le s) (canopy_open.mem_nhds hz) (head_term_ct n s) hg
    (fun u hu x _ => hd u hu x)).differentiableAt.differentiableWithinAt

def terrace := {z : ℂ | z ≠ 0 ∧ z.im ∈ Ico (0:ℝ) Real.pi}
theorem terrace_sub : terrace ⊆ canopy := by
  intro z hz
  change sinh z ≠ 0
  rw [←kernelZ_sinh]
  exact mul_ne_zero hz.1 (kernelZ_ne hz.2)

theorem terrace_track {z : ℂ} (hz : z ∈ terrace) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    track I z t ∈ terrace := by
  rcases ht.2.eq_or_lt with e|h
  · simpa [track,e] using hz
  have he : (track I z t).im = 1+t*(z.im-1) := by simp [track]
  have hp : 0 < (track I z t).im := by rw [he];nlinarith [mul_nonneg ht.1 hz.2.1]
  refine ⟨fun hn => hp.ne' (by rw [hn,zero_im]),hp.le,?_⟩
  rw [he]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hz.2.2.le),
    mul_pos (sub_pos.mpr h) (show 0 < Real.pi-1 by linarith [Real.pi_gt_three])]

theorem head_prim (n : ℕ) (s : ℝ) {z : ℂ} (hz : z ∈ terrace) :
    HasDerivAt (headPrim n s) (headInt n s z) z :=
  direct_deriv canopy_open (head_diff n s) (fun _ ht => terrace_sub (terrace_track hz ht))

end Lag
