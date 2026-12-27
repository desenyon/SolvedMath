module
public import L.Motion
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

@[simp] theorem endpoint_im (s p : ℝ) : (endpoint s p).im = theta s p := posZ_im _ _

variable {s p : ℝ} (hs : s ∈ Ioo 0 4)
include hs
theorem end_points :
    endpoint s (-boundary s) = -(width s:ℂ) ∧ endpoint s (boundary s) = ↑(width s) := by
  have h := (boundary_mem hs).1
  have hp := boundary_subset hs (right_mem_Icc.mpr (neg_le_self h.le))
  have hz : (0:ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
  have h₁ := theta_end hs (left_mem_Icc.mpr (neg_le_self h.le)) (fun e => lt_irrefl _ e.1)
  have h₂ := theta_end hs (right_mem_Icc.mpr (neg_le_self h.le)) (fun e => lt_irrefl _ e.2)
  simp [endpoint,rim,posZ,h₁,h₂,meridian_neg hp hz,meridian_unique hp hz
    (rfl : absc (width s) 0 = boundary s)]

theorem end_terrace (hp : p ∈ spanAt s) : endpoint s p ∈ terrace := by
  refine ⟨?_,by rw [endpoint_im];exact ⟨(theta_spec hs hp).1.1,theta_lt hs hp⟩⟩
  rcases hp.1.eq_or_lt with h|h
  · rw [←h,(end_points hs).1]
    exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (width_pos hs).ne')
  rcases hp.2.eq_or_lt with e|e
  · rw [e,(end_points hs).2];exact ofReal_ne_zero.mpr (width_pos hs).ne'
  exact endpoint_ne hs ⟨h,e⟩

theorem end_null (hp : p ∈ spanAt s) : 1 + sliceD s p (endpoint s p) = 0 := by
  have h : closure (coreAt s) = spanAt s := closure_Ioo (by linarith [(boundary_mem hs).1])
  have hc : ContinuousOn (fun q => 1 + sliceD s q (endpoint s q)) (spanAt s) := by
    have hk := kernelZ_diff.continuous
    have he := endpoint_ct hs
    unfold sliceD;fun_prop
  refine ContinuousWithinAt.eq_const_of_mem_closure (f:=fun q => 1 + sliceD s q (endpoint s q)) (x:=p) (hc p hp |>.mono (core_sub s))
    (by rwa [h]) ?_
  intro q hq
  obtain ⟨hn,_⟩ := end_terrace hs (core_sub s hq)
  have hg : sinh (endpoint s q) ≠ 0 := terrace_sub (end_terrace hs (core_sub s hq))
  have he := root_eq hs hq
  rw [surface,cothHalf] at he
  rw [sliceD,kernelZ_eq hn]
  push_cast
  field_simp at he ⊢
  linear_combination he

theorem rootRate_ct : ContinuousOn (rootRate s) (coreAt s) := by
  have hn (p) (hp : p ∈ coreAt s) : velocity p (theta s p) ≠ 0 := by
    intro h
    exact (velocity_pos (theta_mem hs hp) p).ne' (by rw [h,zero_im])
  have hd : DifferentiableOn ℂ (surface 0) canopy := by
    unfold surface cothHalf
    fun_prop (disch:=exact fun z h => h)
  have hct := (hd.analyticOnNhd canopy_open).deriv.continuousOn
  have h₁ := (endpoint_ct hs).mono (core_sub s)
  have h₂ := hct.comp h₁ (fun _ h => terrace_sub (end_terrace hs (core_sub s h)))
  have h₃ : ContinuousOn (fun p => velocity p (theta s p)) (coreAt s) := by
    refine (h₂.sub (show ContinuousOn (fun p : ℝ => 2*(p:ℂ)) (coreAt s) by fun_prop)).congr ?_
    intro p hp
    have e : surface p = fun z => surface 0 z - (2*(p:ℂ))*z := by
      funext z;simp [surface];ring
    have hh := (hd.differentiableAt (canopy_open.mem_nhds
      (terrace_sub (end_terrace hs (core_sub s hp))))).hasDerivAt
    change velocity p (theta s p) = deriv (surface 0) (endpoint s p) - 2*(p:ℂ)
    rw [velocity,e]
    simpa only [mul_one,Function.comp_apply,endpoint] using!
      (hh.sub ((hasDerivAt_id' (endpoint s p)).const_mul (2*(p:ℂ)))).deriv
  exact (continuousOn_const.mul h₁).div h₃ hn
end Lag
