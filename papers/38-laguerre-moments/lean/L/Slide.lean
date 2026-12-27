module
public import L.Paint
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology MeasureTheory

def dragInt (n : ℕ) (s p : ℝ) := ∫ x in (0:ℝ)..Real.pi/2, dragTerm n s p x
def massPrim (n : ℕ) (s p : ℝ) :=
  (headPrim n s (endpoint s p) + dragInt n s p).im / Real.pi^2

variable {s p : ℝ} (hs : s ∈ Ioo 0 4) (n : ℕ)
include hs

theorem mass_jump : massPrim n s (-boundary s) - massPrim n s (boundary s) = cutTrace n s := by
  have e (q : ℝ) (hq : theta s q = 0) : dragInt n s q = 0 := by
    simp [dragInt,dragTerm,speed,travel,pitch,hq]
  have h := (boundary_mem hs).1
  have h₁ := theta_end hs (left_mem_Icc.mpr (neg_le_self h.le)) (fun e => lt_irrefl _ e.1)
  have h₂ := theta_end hs (right_mem_Icc.mpr (neg_le_self h.le)) (fun e => lt_irrefl _ e.2)
  rw [massPrim,massPrim,e _ h₁,e _ h₂,add_zero,add_zero,(end_points hs).1,(end_points hs).2,
    ←sub_div,head_jump n s (width_pos hs),mul_div_cancel_left₀ _ (by positivity)]

theorem slide_top (hp : p ∈ spanAt s) : slide n s p (Real.pi/2) =
    -(headInt n s (endpoint s p) * rootRate s p) := by
  rw [slide,paint,wire_top,paramSpeed_top,value,corr_head hs (end_terrace hs hp) n
    (end_null hs hp),neg_mul]

namespace Film
variable {L : FieldZ} (h : Film L)
include h

theorem slide_zero (hp : p ∈ spanAt s) : (slide n s p 0).im = 0 := by
  have hr : (wire s p 0).im = 0 := by rw [wire_bow,bow,posZ_im];simp
  have hz : wire s p 0 = ↑(wire s p 0).re := Complex.ext rfl hr
  have hv := h.valid hs hp (left_mem_Icc.mpr quarter_le)
  have he : (paint n s p 0).im = 0 := by
    rw [paint,hz]
    exact value_real hs n (hz ▸ hv)
  have hp' : (paramSpeed s p 0).im = 0 := by simp [paramSpeed,arch]
  simp [slide,hp',he]

theorem drag_integral (hp : p ∈ coreAt s) :
    (∫ x in (0:ℝ)..Real.pi/2, dragP L n s p x) =
      -(headInt n s (endpoint s p) * rootRate s p) - slide n s p 0 -
      (p:ℂ)^n * ∫ x in (0:ℝ)..Real.pi/2, ink L s p x := by
  obtain ⟨ha,hb,_⟩ := h.slide_ct hs n
  have hv := (param_fix hb hp).intervalIntegrable_of_Icc (μ:=volume) quarter_le
  have hi := (param_fix (h.strokes hs).2 hp).intervalIntegrable_of_Icc (μ:=volume) quarter_le
  unfold dragP
  rw [intervalIntegral.integral_sub hv (hi.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le quarter_le (param_fix ha hp)
      (fun _ hx => (h.drag_rate hs n hp hx).1) hv,slide_top hs n (core_sub s hp)]

theorem mass_ct : ContinuousOn (massPrim n s) (spanAt s) := by
  have hd := param_ct quarter_le (h.paint_ct hs n).2
  have hg : ContinuousOn (fun q => headPrim n s (endpoint s q)) (spanAt s) := by
    intro q hq
    exact (head_prim n s (end_terrace hs hq)).continuousAt.comp_continuousWithinAt
      (endpoint_ct hs q hq)
  exact (continuous_im.comp_continuousOn (hg.add hd)).div_const _

theorem mass_deriv (hp : p ∈ coreAt s) :
    HasDerivAt (massPrim n s) (-(p^n * Cert.rate (productZ L) s p)) p := by
  have hf := param_deriv quarter_le ((core_open s).mem_nhds hp)
    ((h.paint_ct hs n).2.mono (panel_sub s)) (h.slide_ct hs n).2.2
    (fun _ hq _ hx => (h.drag_rate hs n hq hx).2)
  rw [h.drag_integral hs n hp] at hf
  have hg := (head_prim n s (end_terrace hs (core_sub s hp))).comp p (endpoint_deriv hs hp)
  have he := (imCLM.hasFDerivAt.comp_hasDerivAt p (hg.add hf)).div_const (Real.pi^2)
  have hi := (param_fix (h.strokes hs).2 hp).intervalIntegrable_of_Icc (μ:=volume) quarter_le
  have hm : (∫ x in (0:ℝ)..Real.pi/2, ink L s p x).im =
      Cert.swing (productZ L p) (p/8) (theta s p) := by
    have h₁ := imCLM.intervalIntegral_comp_comm hi
    simp only [imCLM_apply,ink_im] at h₁
    exact h₁.symm
  convert he using 1 <;> try rfl
  rw [imCLM_apply,add_im,sub_im,sub_im,neg_im,h.slide_zero hs n (core_sub s hp),
    mul_im,mul_im,←ofReal_pow,ofReal_re,ofReal_im,hm,Cert.rate]
  ring

omit hs in
theorem profile : Profile (Cert.rate (productZ L)) := by
  exact Cert.to_profile (fun _ hp => h.balance hp) (fun _ hs => h.rate_ct hs)
    (fun n s hs => ⟨massPrim n s,h.mass_ct hs n,fun _ hp => h.mass_deriv hs n hp,mass_jump hs n⟩)
end Film
end Lag
