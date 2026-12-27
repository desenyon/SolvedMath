module
public import L.Meridian
@[expose] public section
noncomputable section
namespace Lag
open Complex Set

def posZ (a b : ℝ) : ℂ := a + b * I

@[simp] theorem posZ_re (a b : ℝ) : (posZ a b).re = a := by simp [posZ]
@[simp] theorem posZ_im (a b : ℝ) : (posZ a b).im = b := by simp [posZ]

theorem sinh_posZ (a b : ℝ) :
    sinh (posZ a b) = ↑(Real.sinh a * Real.cos b) + ↑(Real.cosh a * Real.sin b) * I := by
  rw [posZ,sinh_add,cosh_mul_I,sinh_mul_I]
  push_cast
  ring

theorem cosh_posZ (a b : ℝ) :
    cosh (posZ a b) = ↑(Real.cosh a * Real.cos b) + ↑(Real.sinh a * Real.sin b) * I := by
  rw [posZ,cosh_add,cosh_mul_I,sinh_mul_I]
  push_cast
  ring

theorem sinh_strip (a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) : sinh (posZ a b) ≠ 0 := by
  intro h
  have hp := mul_pos (Real.cosh_pos a) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have he := congrArg Complex.im h
  rw [sinh_posZ,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,zero_im] at he
  exact hp.ne' he

def cothHalf (z : ℂ) := (cosh z+1)/sinh z

theorem half_strip (a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    cothHalf (posZ a b) = (↑(Real.sinh a) - Real.sin b*I)/↑(gap a b) := by
  rw [cothHalf,div_eq_div_iff (sinh_strip a hb)
    (ofReal_ne_zero.mpr (strip_gap_pos a (Ioo_subset_Ioc_self hb)).ne'),sinh_posZ,cosh_posZ]
  apply Complex.ext <;> simp only [gap,mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,
    ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,zero_add,add_zero]
  · linear_combination (Real.cos b) * (Real.cosh_sq_sub_sinh_sq a) +
      -(Real.cosh a) * (Real.sin_sq_add_cos_sq b)
  · ring

def surface (p : ℝ) (z : ℂ) := 2*z*(cothHalf z-p)

theorem surface_eq (p a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    surface p (posZ a b) = cap a b + 2*posZ a b*(↑(absc a b)-p) := by
  rw [surface,half_strip a hb,cap,absc,posZ,Real.sinc_of_ne_zero hb.1.ne']
  push_cast
  have hg := ofReal_ne_zero.mpr (strip_gap_pos a (Ioo_subset_Ioc_self hb)).ne'
  have ht := ofReal_ne_zero.mpr hb.1.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem surface_diff (p a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    DifferentiableAt ℂ (surface p) (posZ a b) := by
  unfold surface cothHalf
  fun_prop (disch:=exact sinh_strip a hb)

theorem surface_im (p a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    (deriv (surface p) (posZ a b)).im = 2*b*rateA a b := by
  have h₁ : HasDerivAt (fun x => posZ x b) 1 a := by
    simpa only [ofReal_one] using! ((hasDerivAt_id' a).ofReal_comp.add_const (b*I))
  have h₂ := (surface_diff p a hb).hasDerivAt.scomp a h₁
  rw [one_smul] at h₂
  have hv := imCLM.hasFDerivAt.comp_hasDerivAt a h₂
  have e : (fun x => (surface p (posZ x b)).im) =
      fun x => 2*b*(absc x b - p) := by
    ext x
    rw [surface_eq p x hb]
    simp [mul_im]
  change HasDerivAt (fun x => (surface p (posZ x b)).im) _ a at hv
  rw [e] at hv
  exact hv.unique (((absc_deriv (strip_gap_pos a (Ioo_subset_Ioc_self hb)).ne').sub_const p).const_mul _)

end Lag
