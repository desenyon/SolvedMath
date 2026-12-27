module
public import L.Slice
public import L.Moments
@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory
open Set hiding pi
open Real (pi)

theorem rect_integrable {a b : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (fun _ h => ⟨Ioc_subset_Icc_self h.1,Ioc_subset_Icc_self h.2⟩)

theorem mean_switch (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    mean (fun x => (∫ u in (0:ℝ)..pi, f x u)/pi) =
      (∫ u in (0:ℝ)..pi, mean (fun x => f x u))/pi := by
  simp only [mean,integral_div,intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*pi by positivity)]
  rw [integral_integral_swap (rect_integrable hf),div_right_comm]

theorem re_ave (f : ℝ → ℂ) (h : Continuous f) :
    mean (fun x => (f x).re) = (ave f).re := by
  have he : (∫ x in (0:ℝ)..2*pi, (f x).re) = (∫ x in (0:ℝ)..2*pi, f x).re :=
    reCLM.intervalIntegral_comp_comm (h.intervalIntegrable _ _)
  rw [mean,he,ave,show (2*(pi:ℂ)) = ↑(2*pi:ℝ) by push_cast;rfl,div_ofReal_re]

theorem part_mean (b j : ℕ) (u : ℝ) :
    mean (fun x => arcPart b j x 0 u) = (ang u * (ang u ^ j * spectral b (ang u))).re := by
  let z := ang u
  let r := z*z^j/sinh z
  have e (x) : arcPart b j x 0 u = (r * ray z x^b).re := by
    unfold arcPart level r z
    simp only [ofReal_zero,zero_div,sub_zero]
    congr 1
    ring
  simp_rw [e]
  rw [re_ave _ (by unfold ray;fun_prop),ave_mul,spectral]
  unfold r z
  congr 1
  ring

theorem slice_zero (b j : ℕ) : mean (fun x => slice b j x 0) = coeffTrace b j := by
  have h := mean_switch (fun x u => arcPart b j x 0 u)
    (part_ct b j continuous_fst continuous_const continuous_snd)
  simp_rw [part_mean] at h
  exact h

end Lag
