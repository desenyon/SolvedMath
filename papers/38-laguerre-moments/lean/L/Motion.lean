module
public import L.Value
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

variable {s x dp : ℝ} {dz : ℂ} {p : ℝ → ℝ} {z : ℝ → ℂ}
  (hs : s ∈ Ioo 0 4) (hp : HasDerivAt p dp x) (hz : HasDerivAt z dz x)
  (hi : (z x).im ∈ Ioo 0 Real.pi) (hl : 0 < (1 + sliceD s (p x) (z x)).re)
include hs hp hz hi hl

theorem shadow_rate :
    ∃ v : ℂ, HasDerivAt (fun u => shadow s (p u) (z u)) v x ∧
      2 * light s (p x) (z x) * v = tiltD s (p x) (z x) * dz - dp := by
  have h := Ioo_subset_Ico_self hi
  have hf := (focus_diff s h).hasDerivAt.scomp x hz
  have hg := (hasDerivAt_sinh (z x)).scomp x hz
  have hd : DifferentiableAt ℝ (fun u => 1 + sliceD s (p u) (z u)) x :=
    (((hasDerivAt_cosh (z x)).scomp x hz).sub (hp.ofReal_comp.mul hg) |>.sub
      (((kernelZ_diff _).hasDerivAt.scomp x hz).const_mul (↑(s/2):ℂ)) |>.const_add 1).differentiableAt
  have he := Cert.sqrt_chain hd.hasDerivAt hl
  let w := fun u => shadow s (p u) (z u)
  have hw : DifferentiableAt ℝ w x :=
    ((hf.sub hp.ofReal_comp).div (he.add_const (origin s:ℂ)) (light_sum hs _ _)).differentiableAt
  have ht := hw.hasDerivAt
  refine ⟨_,ht,?_⟩
  have hq := hf.sub (ht.mul ((ht.mul hg).const_add (2*(origin s:ℂ))))
  have ha : (fun t => (p t:ℂ)) =ᶠ[𝓝 x] fun t => coord s (z t) (w t) := by
    filter_upwards [(continuous_im.continuousAt.comp (f:=z) hz.continuousAt).eventually
      (isOpen_Ioo.mem_nhds hi)] with t hmem
    exact (coord_shadow hs _ (Ioo_subset_Ico_self hmem)).symm
  have hh := hp.ofReal_comp.unique (hq.congr_of_eventuallyEq ha)
  simp only [Function.comp_apply,Pi.mul_apply,smul_eq_mul] at hh
  rw [tiltD,←ray_shadow hs _ h,rayPoint]
  change 2*((origin s:ℂ)+w x*sinh (z x))*deriv w x =
    (deriv (focus s) (z x)-w x^2*cosh (z x))*dz - dp
  rw [hh];ring

theorem value_rate (n : ℕ) (hr : 0 < (1 - sliceD s (p x) (z x)).re) :
    HasDerivAt (fun u => value n s (p u) (z u))
      (dz * side n s (p x) (z x) + (tiltD s (p x) (z x) * dz - dp) /
        light s (p x) (z x) * factorD n s (p x) (z x)) x := by
  have h : Valid s (p x) (z x) := ⟨Ioo_subset_Ico_self hi,hl.le,hr⟩
  obtain ⟨v,hv,he⟩ := shadow_rate hs hp hz hi hl
  have hc := ((h.reg hs n).1.restrictScalars ℝ).comp_hasDerivAt
    (f:=fun t => (z t,shadow s (p t) (z t))) x (hz.prodMk hv)
  have hq : tubeD (fan n s) (z x,shadow s (p x) (z x)) (dz,v) =
      dz * side n s (p x) (z x) + (tiltD s (p x) (z x) * dz - dp) /
        light s (p x) (z x) * factorD n s (p x) (z x) := by
    rw [fan_expand n h.strip (fun _ => cover_slit hs h.strip h.right),
      ribbon,coord_shadow hs _ h.strip,cover_shadow hs _ h.strip,←he]
    have hn : light s (p x) (z x) ≠ 0 := Cert.sqrt_nonzero hl
    unfold side factorD
    rw [mul_right_comm (2:ℂ),mul_div_cancel_right₀ _ hn]
    ring
  rw [←hq]
  exact hc
end Lag
