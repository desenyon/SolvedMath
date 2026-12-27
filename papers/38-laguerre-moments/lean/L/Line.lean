module
public import L.Param
@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory Set Filter Topology

def track (a z : ℂ) (t : ℝ) := a + t*(z-a)
def directInt (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ∫ t in (0:ℝ)..1, (z-a)*f (track a z t)
def directRate (a : ℂ) (f : ℂ → ℂ) (z : ℂ) (t : ℝ) :=
  f (track a z t)+(z-a)*t*deriv f (track a z t)

variable {f : ℂ → ℂ} {S : Set ℂ} {a z : ℂ}
theorem direct_parts {t : ℝ} (h : DifferentiableAt ℂ f (track a z t)) :
    HasDerivAt (fun w => (w-a)*f (track a w t)) (directRate a f z t) z ∧
    HasDerivAt (fun u : ℝ => (u:ℂ)*f (track a z u)) (directRate a f z t) t := by
  have hx : HasDerivAt (fun w => track a w t) (t:ℂ) z := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' z).sub_const a).const_mul (t:ℂ)).const_add a)
  have hy : HasDerivAt (track a z) (z-a) t := by
    simpa only [ofReal_one,one_mul] using!
      ((((hasDerivAt_id' t).ofReal_comp.mul_const (z-a)).const_add a))
  constructor
  · simpa only [directRate,one_mul,mul_assoc,mul_comm (deriv f (track a z t))] using!
      (((hasDerivAt_id' z).sub_const a).mul (h.hasDerivAt.comp z hx))
  · simpa only [directRate,ofReal_one,one_mul,smul_eq_mul,
      mul_comm (z-a) (t:ℂ),mul_assoc] using!
      ((hasDerivAt_id' t).ofReal_comp.mul (h.hasDerivAt.scomp t hy))

theorem direct_deriv (hs : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (h : ∀ t ∈ Icc (0:ℝ) 1, track a z t ∈ S) :
    HasDerivAt (directInt a f) (f z) z := by
  have ht : Continuous (Function.uncurry (track a)) := by unfold Function.uncurry track;fun_prop
  obtain ⟨u,hu,he⟩ := narrow (hs.preimage ht) isCompact_Icc (x:=z)
    (K:=Icc (0:ℝ) 1) h
  have ht' := hf.continuousOn.comp ht.continuousOn he
  have hh := (hf.analyticOnNhd hs).deriv.continuousOn.comp ht.continuousOn he
  have hG : ContinuousOn (Function.uncurry (directRate a f)) (u ×ˢ Icc 0 1) :=
    ht'.add ((((continuous_fst.sub continuous_const).mul
      (continuous_ofReal.comp continuous_snd)).continuousOn).mul hh)
  have hi : IntervalIntegrable (directRate a f z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact param_fix hG (mem_of_mem_nhds hu)
  have e : (∫ t in (0:ℝ)..1, directRate a f z t) = f z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun u : ℝ => (u:ℂ)*f (track a z u)) _ hi]
    · simp [track]
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (direct_parts (hf.differentiableAt (hs.mem_nhds (h t ht)))).2
  have hD := param_deriv (F:=fun w t => (w-a)*f (track a w t)) zero_le_one hu
    ((continuous_fst.sub continuous_const).continuousOn.mul ht') hG
    (fun w hw t ht => (direct_parts (a:=a) (z:=w)
      (hf.differentiableAt (hs.mem_nhds (@he (w,t) ⟨hw,Ioo_subset_Icc_self ht⟩)))).1)
  rw [e] at hD
  exact hD
end Lag
