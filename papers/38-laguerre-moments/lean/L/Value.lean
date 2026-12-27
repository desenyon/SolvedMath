module
public import L.Match
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology MeasureTheory

def value (n : ℕ) (s p : ℝ) (z : ℂ) := correction n s (z,shadow s p z)
def side (n : ℕ) (s p : ℝ) (z : ℂ) := sideD n s (z,shadow s p z)
def tiltD (s p : ℝ) (z : ℂ) := deriv (focus s) z - shadow s p z ^ 2 * cosh z
def factorD (n : ℕ) (s p : ℝ) (z : ℂ) := (p:ℂ)^n / (1 - sliceD s p z).sqrt

structure Valid (s p : ℝ) (z : ℂ) : Prop where
  strip : z.im ∈ Ico 0 Real.pi
  left : 0 ≤ (1 + sliceD s p z).re
  right : 0 < (1 - sliceD s p z).re

theorem sqrt_real' {z : ℂ} (h : 0 ≤ z.re) (hi : z.im = 0) : z.sqrt.im = 0 := by
  rcases h.eq_or_lt with e|e
  · have he : z=0 := Complex.ext e.symm hi
    rw [sq_eq_zero_iff.mp ((Cert.sqrt_square _).trans he),zero_im]
  exact (mul_eq_zero.mp ((Cert.sqrt_components z).2.1.trans hi)).resolve_left
    (mul_ne_zero two_ne_zero (Cert.sqrt_re_pos e).ne')

variable {s p r : ℝ} {z : ℂ} (hs : s ∈ Ioo 0 4) (n : ℕ)
include hs

theorem value_real (h : Valid s p r) : (value n s p r).im = 0 := by
  have hl : (light s p r).im = 0 :=
    sqrt_real' h.left (by simp [sliceD_real])
  have hv : (shadow s p r).im = 0 := by
    simp [shadow,div_im,hl,focus_real]
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContinuousAt (fun u : ℝ => fan n s ((↑r,shadow s p r),u)) t := by
    have ha := ribbon_an (s:=s) n (x:=(t:ℂ)) (f:=fun _ => (r:ℂ))
      (g:=fun u => u * shadow s p r) analyticAt_const (analyticAt_id.mul analyticAt_const)
      h.strip (cover_slit hs h.strip h.right ht)
    exact continuousAt_const.mul (ha.continuousAt.comp continuous_ofReal.continuousAt)
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (fan n s ((↑r,shadow s p r),t)).im = 0 := by
    let a := (t:ℂ)*shadow s p r
    have ha : a.im = 0 := by simp [a,hv]
    have hu : (rayPoint s r a).im = 0 := by simp [rayPoint,ha,←ofReal_sinh]
    have he : (cover s r a).im = 0 := by simp [cover,sq,hu]
    have hp := (mem_slitPlane_iff.mp (cover_slit hs h.strip h.right ht)).resolve_right
      (not_not.mpr he)
    have hq : (cover s r a).sqrt.im = 0 := sqrt_real' hp.le he
    have hf : (coord s r a).im = 0 := by simp [coord,ha,focus_real,←ofReal_sinh]
    have hg : (coord s r a ^ n).im = 0 := by
      have e : coord s r a = ↑(coord s r a).re := Complex.ext rfl hf
      rw [e,←ofReal_pow,ofReal_im]
    change (shadow s p r * (2 * coord s r a ^ n / (cover s r a).sqrt)).im = 0
    simp [hv,hg,hq,div_im]
  have hi := (show ContinuousOn (fun u : ℝ => fan n s ((↑r,shadow s p r),u)) (Icc 0 1)
    from fun t ht => (h₁ t ht).continuousWithinAt).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have hj := imCLM.intervalIntegral_comp_comm hi
  change _ = (value n s p r).im at hj
  rw [←hj]
  conv_rhs => rw [←intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=1) (μ:=volume)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => hh t ht

theorem Valid.reg (h : Valid s p z) :
    HasFDerivAt (correction n s) (tubeD (fan n s) (z,shadow s p z)) (z,shadow s p z) ∧
    ContinuousAt (tubeD (fan n s)) (z,shadow s p z) :=
  fan_reg n h.strip fun _ => cover_slit hs h.strip h.right

theorem Valid.ct (h : Valid s p z) :
    ContinuousAt (Function.uncurry (value n s)) (p,z) ∧
    ContinuousAt (Function.uncurry (side n s)) (p,z) ∧
    ContinuousAt (Function.uncurry (tiltD s)) (p,z) ∧
    ContinuousAt (Function.uncurry (factorD n s)) (p,z) := by
  have hd : ContinuousAt (Function.uncurry (sliceD s)) (p,z) := by
    have hk := kernelZ_diff.continuous
    unfold Function.uncurry sliceD;fun_prop
  have h₁ : ContinuousAt (fun q : ℝ × ℂ => (q.1:ℂ)) (p,z) := by fun_prop
  have h₂ : ContinuousAt (fun q : ℝ × ℂ => q.2) (p,z) := continuousAt_snd
  have h₃ := (continuousAt_const (y:=(1:ℂ))).add hd
  have h₄ := (continuousAt_const (y:=(1:ℂ))).sub hd
  have hl := (continuousAt_sqrt (Or.inl h.left)).comp_of_eq h₃ rfl
  have hf := focus_an s h.strip
  have hv := ((hf.continuousAt.comp_of_eq h₂ rfl).sub h₁).div
    (hl.add (continuousAt_const (y:=(origin s:ℂ)))) (light_sum hs p z)
  have hw := h₂.prodMk hv
  obtain ⟨ha,hb⟩ := h.reg hs n
  refine ⟨ha.continuousAt.comp_of_eq hw rfl,?_,?_,?_⟩
  · exact (hb.clm_apply (continuousAt_const (y:=((1,0):PairZ)))).comp_of_eq hw rfl
  · exact (hf.deriv.continuousAt.comp_of_eq h₂ rfl).sub
      ((hv.pow 2).mul (continuous_cosh.continuousAt.comp h₂))
  exact (h₁.pow n).div ((continuousAt_sqrt (Or.inl h.right.le)).comp_of_eq h₄ rfl)
    (Cert.sqrt_nonzero h.right)
end Lag
