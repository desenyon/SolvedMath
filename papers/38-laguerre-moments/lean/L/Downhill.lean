module
public import L.Ridge
@[expose] public section
noncomputable section
namespace Lag.Wide
open Real Set Cert Pack Divided Filter Topology

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π)
  (ha : 0 < meridian p b)
include hp hb

theorem constant_ratio :
    p = heart (fog p b) (meridian p b*fog p b) (cos b) (sinc b) := by
  rw [fog,heart_eq hb,meridian_eq hp (Ioo_subset_Icc_self hb)]

theorem slope_product :
    let a := meridian p b
    bend p b * (cosh a - sinc b - p*sinh a) = -b*(a*dropS b-p*sinc b) := by
  have hd := meridian_deriv hp hb
  have ht := (circle_marks hb.1).2.2
  have hc : HasDerivAt cos (-(b*sinc b)) b := by
    rw [sinc_of_ne_zero hb.1.ne',mul_div_cancel₀ _ hb.1.ne']
    exact Real.hasDerivAt_cos b
  have hh := ((hd.cosh.sub hc).const_mul p).sub (hd.sinh.sub (hd.mul ht))
  have he : (fun _ => (0:ℝ)) =ᶠ[𝓝 b] (fun y => p*gap (meridian p y) y -
      (sinh (meridian p y)-meridian p y*sinc y)) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with y hy
    have hh := meridian_eq hp (Ioo_subset_Icc_self hy)
    rw [absc,div_eq_iff (strip_gap_pos _ (Ioo_subset_Ioc_self hy)).ne'] at hh
    exact (sub_eq_zero.mpr hh.symm).symm
  have hv := (hh.congr_of_eventuallyEq he).unique (hasDerivAt_const b 0)
  dsimp only [dropS]
  linear_combination -hv

include ha
theorem fall_eq :
    fall p b = (meridian p b*dropS b-p*sinc b) /
      (cosh (meridian p b)-sinc b-p*sinh (meridian p b)) := by
  have he := meridian_eq hp (Ioo_subset_Icc_self hb)
  have hg := base_pos hb (meridian p b)
  rw [he] at hg
  have hh := shine hb (meridian p b)
  rw [fall,rateW,ratioQ,fog,base_formula hb _ ha,he]
  field_simp

theorem falls : bend p b = -b*fall p b := by
  have he := meridian_eq hp (Ioo_subset_Icc_self hb)
  have hg := base_pos hb (meridian p b)
  rw [he] at hg
  rw [fall_eq hp hb ha,←mul_div_assoc,eq_div_iff hg.ne']
  exact slope_product hp hb

def qJet (p b : ℝ) : DR := ⟨ratioQ p b,ratioQ p b*ratioQ p b*fall p b⟩
def dJet (p b : ℝ) : DR := ⟨fog p b,fog p b*fall p b⟩

theorem hill_marks : Mark b (qJet p b) (ratioQ p) ∧ Mark b (dJet p b) (fog p) := by
  have h := meridian_deriv hp hb
  rw [falls hp hb ha] at h
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · have he := (hasDerivAt_const b (1:ℝ)).div h ha.ne'
    convert he using 1
    · rfl
    simp only [qJet,ratioQ]
    field_simp
    ring
  convert h.neg.exp using 1
  · rfl
  simp only [dJet,fog,Pi.neg_apply]
  ring
end Lag.Wide
