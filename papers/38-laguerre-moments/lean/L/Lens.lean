module
public import L.Profile
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

def kernelZ := dslope sinh (0:ℂ)
def sliceD (s p : ℝ) (z : ℂ) := cosh z - p*sinh z - ↑(s/2)*kernelZ z
def focus (s : ℝ) (z : ℂ) :=
  (dslope cosh 0 z - ↑(s/2)*dslope kernelZ 0 z) / kernelZ z

theorem dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Differentiable ℂ (dslope f z) := by
  rw [←differentiableOn_univ,differentiableOn_dslope univ_mem]
  exact hf.differentiableOn

theorem kernelZ_diff : Differentiable ℂ kernelZ := dslope_entire differentiable_sinh _
theorem sliceD_diff (s p : ℝ) : Differentiable ℂ (sliceD s p) :=
  (differentiable_cosh.sub (differentiable_sinh.const_mul _)).sub (kernelZ_diff.const_mul _)

@[simp] theorem kernelZ_zero : kernelZ 0 = 1 := by
  rw [kernelZ,dslope_same,Complex.deriv_sinh,cosh_zero]

theorem off_identity (f : ℂ → ℂ) (z : ℂ) :
    z * dslope f 0 z = f z - f 0 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz]

theorem kernelZ_sinh (z : ℂ) : z * kernelZ z = sinh z := by
  simpa only [kernelZ,sinh_zero,sub_zero] using off_identity sinh z

theorem kernelZ_eq {z : ℂ} (hz : z ≠ 0) : kernelZ z = sinh z / z := by
  rw [eq_div_iff hz,mul_comm,kernelZ_sinh]

theorem kernelZ_ne {z : ℂ} (h : z.im ∈ Ico (0:ℝ) Real.pi) : kernelZ z ≠ 0 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [kernelZ_eq hz]
  refine div_ne_zero ?_ hz
  rcases h.1.eq_or_lt with he|he
  · have heq : z = ↑z.re := by apply Complex.ext <;> simp [←he]
    have hn : z.re ≠ 0 := by
      intro he';exact hz (heq.trans (by rw [he',ofReal_zero]))
    rw [heq,←ofReal_sinh]
    exact ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hn)
  simpa only [posZ,re_add_im] using sinh_strip z.re (show z.im ∈ Ioo 0 Real.pi from ⟨he,h.2⟩)

theorem focus_diff (s : ℝ) {z : ℂ} (h : z.im ∈ Ico (0:ℝ) Real.pi) :
    DifferentiableAt ℂ (focus s) z :=
  ((dslope_entire differentiable_cosh 0 z).sub
    ((dslope_entire kernelZ_diff 0 z).const_mul _)).div (kernelZ_diff z) (kernelZ_ne h)

theorem focus_eq (s p : ℝ) {z : ℂ} (h : z.im ∈ Ico (0:ℝ) Real.pi) :
    (focus s z - p) * sinh z = sliceD s p z - (1-↑(s/2)) := by
  have e : focus s z * sinh z = cosh z - 1 - ↑(s/2)*(kernelZ z - 1) := by
    rw [focus,←kernelZ_sinh,mul_comm z,←mul_assoc,div_mul_cancel₀ _ (kernelZ_ne h)]
    rw [mul_comm, mul_sub,←mul_assoc z, mul_right_comm z,
      off_identity,off_identity,cosh_zero,kernelZ_zero,mul_comm (kernelZ z - 1)]
  rw [sub_mul,e,sliceD]
  ring

theorem sliceD_real (s p r : ℝ) : (sliceD s p r).im = 0 := by
  have he : (kernelZ r).im = 0 := by
    by_cases hr : r=0
    · simp [hr]
    rw [kernelZ_eq (ofReal_ne_zero.mpr hr),←ofReal_sinh,←ofReal_div,ofReal_im]
  simp only [sliceD,←ofReal_cosh,←ofReal_sinh,sub_im,mul_im,ofReal_im,he]
  ring

theorem focus_real (s r : ℝ) : (focus s r).im = 0 := by
  have h (t : ℝ) : (t:ℂ).im ∈ Ico (0:ℝ) Real.pi := by simp [Real.pi_pos]
  have hh (t : ℝ) (ht : t ≠ 0) : (focus s t).im = 0 := by
    have eq := congrArg Complex.im (focus_eq s 0 (h t))
    simp only [ofReal_zero,sub_zero,←ofReal_sinh,mul_im,ofReal_im,mul_zero,zero_add,
      sub_im,sliceD_real,one_im] at eq
    exact (mul_eq_zero.mp eq).resolve_right (Real.sinh_ne_zero.mpr ht)
  by_cases hr : r=0
  · subst r
    have ht : ContinuousAt (fun t : ℝ => (focus s t).im) 0 :=
      continuous_im.continuousAt.comp
        ((focus_diff s (h 0)).continuousAt.comp continuous_ofReal.continuousAt)
    refine tendsto_nhds_unique (ht.continuousWithinAt (s:=({0}:Set ℝ)ᶜ)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hh t ht).symm
  exact hh r hr

end Lag
