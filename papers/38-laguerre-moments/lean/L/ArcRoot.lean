module
public import L.Root

@[expose] public section
noncomputable section
namespace Lag
open Complex Filter Topology Set

variable {s p : ℝ} (hs : s ∈ Ioo 0 4)
include hs

theorem root_re_ct : ContinuousOn (fun q => meridian q (theta s q)) (spanAt s) := by
  intro p hp
  have ht := boundary_subset hs hp
  have hb := (theta_spec hs hp).1
  have he := meridian_eq ht hb
  have hc (x) : Tendsto (fun q => absc x (theta s q)) (𝓝[spanAt s] p) (𝓝 (absc x (theta s p))) :=
    (absc_ct_b x _).tendsto.comp (theta_ct hs p hp)
  have hi : Tendsto (fun q => q) (𝓝[spanAt s] p) (𝓝 p) := nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h : absc x (theta s p) < p := (absc_mono hb hx).trans_eq he
    filter_upwards [self_mem_nhdsWithin,Tendsto.eventually_lt (hc x) hi h]
      with q hq hl
    have hu := (theta_spec hs hq).1
    exact (absc_mono hu).lt_iff_lt.mp (hl.trans_eq (meridian_eq (boundary_subset hs hq) hu).symm)
  · intro x hx
    have h : p < absc x (theta s p) := he.symm.trans_lt (absc_mono hb hx)
    filter_upwards [self_mem_nhdsWithin,Tendsto.eventually_lt hi (hc x) h]
      with q hq hl
    have hu := (theta_spec hs hq).1
    exact (absc_mono hu).lt_iff_lt.mp ((meridian_eq (boundary_subset hs hq) hu).trans_lt hl)

theorem endpoint_ct : ContinuousOn (endpoint s) (spanAt s) := by
  have hr := root_re_ct hs
  have hi := theta_ct hs
  unfold endpoint rim posZ
  fun_prop

theorem endpoint_ne (hp : p ∈ coreAt s) : endpoint s p ≠ 0 := by
  intro h
  have hb := (theta_mem hs hp).1
  apply hb.ne'
  rw [←posZ_im (meridian p (theta s p)) (theta s p),←rim,←endpoint,h,zero_im]

theorem surface_step (hp : p ∈ coreAt s) {q : ℝ} (hq : q ∈ coreAt s) :
    surface p (endpoint s q) - surface p (endpoint s p) =
      2 * endpoint s q * (↑q - p) := by
  rw [root_eq hs hp,←root_eq hs hq,surface,surface]
  ring

theorem endpoint_inj : InjOn (endpoint s) (coreAt s) := by
  intro p hp q hq e
  have h := surface_step hs hp hq
  rw [e,sub_self] at h
  exact (ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero two_ne_zero (endpoint_ne hs hq))))).symm

def rootRate (s p : ℝ) := 2 * endpoint s p / velocity p (theta s p)

theorem endpoint_deriv (hp : p ∈ coreAt s) : HasDerivAt (endpoint s) (rootRate s p) p := by
  have h₁ := mem_of_superset (core_open s |>.mem_nhds hp) (core_sub s)
  have h₂ := ((endpoint_ct hs).continuousAt h₁).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={p}ᶜ))
  have ht : Tendsto (endpoint s) (𝓝[≠] p) (𝓝[≠] endpoint s p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h₂,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((core_open s).mem_nhds hp)] with q hn hq
    exact fun e => hn (endpoint_inj hs hq hp e)
  have hd : HasDerivAt (surface p) (velocity p (theta s p)) (endpoint s p) :=
    (surface_diff _ _ (theta_mem hs hp)).hasDerivAt
  have hD := hd.tendsto_slope.comp ht
  have hn : velocity p (theta s p) ≠ 0 := fun e => by
    have h := velocity_pos (theta_mem hs hp) p
    rw [e,zero_im] at h;exact lt_irrefl _ h
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((h₂.const_mul 2).div hD hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((core_open s).mem_nhds hp)] with q hn hq
  have hne := sub_ne_zero.mpr (show endpoint s q ≠ endpoint s p from
    fun e => hn (endpoint_inj hs hq hp e))
  change 2 * endpoint s q / slope (surface p) (endpoint s p) (endpoint s q) = _
  rw [slope_def_field,surface_step hs hp hq,slope_def_module,Complex.real_smul,ofReal_inv,
    ofReal_sub]
  have hq0 := endpoint_ne hs hq
  have hz : (q:ℂ)-p ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne (show q ≠ p from hn))
  field_simp

end Lag
