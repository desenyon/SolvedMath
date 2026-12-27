module
public import L.Nested
@[expose] public section
noncomputable section
namespace Lag
open MeasureTheory Set Filter Topology

namespace Nested
variable {α : Type} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {A : ℝ → Set α}
variable (h : Nested ν X A)
include h

theorem size {s : ℝ} (hs : s ∈ Ioo 0 4) :
    ν (A s) = ENNReal.ofReal (cutTrace 0 s) := by
  have h0 := h.eval 0 s hs
  simp only [pow_zero,one_mul,integral_const,smul_eq_mul,mul_one,Measure.real,
    Measure.restrict_apply_univ] at h0
  rw [←h0,ENNReal.ofReal_toReal (h.finite s hs).ne]

theorem size_above {s : ℝ} (hs : s ∈ Ico 0 4) :
    ν (vertical A ⁻¹' Ioi s) = ENNReal.ofReal (cutTrace 0 s) := by
  have hlim := ENNReal.tendsto_ofReal (((cut_ct 0).tendsto s).comp (descend_limit s))
  rw [h.above hs]
  apply tendsto_nhds_unique (tendsto_measure_iUnion_atTop (h.inc hs))
  exact hlim.congr fun n => (h.size (descend_mem hs n)).symm

theorem eval_above (b : ℕ) {s : ℝ} (hs : s ∈ Ico 0 4) :
    (∫ p in vertical A ⁻¹' Ioi s, X p^b ∂ν) = 2^b * cutTrace b s := by
  have he := h.above hs
  have hi : IntegrableOn (fun p => X p^b) (⋃ n, A (descend s n)) ν := by
    rw [←he]
    have : IsFiniteMeasure (ν.restrict (vertical A ⁻¹' Ioi s)) :=
      isFiniteMeasure_restrict.mpr (by rw [h.size_above hs];exact ENNReal.ofReal_ne_top)
    refine (integrable_const ((2:ℝ)^b)).mono' (h.coord.pow_const b).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (h.bound p)) _
  rw [he]
  apply tendsto_nhds_unique
    (tendsto_setIntegral_of_monotone (fun n => h.sets _ (descend_mem hs n)) (h.inc hs) hi)
  have ht := ((cut_ct b).tendsto s).comp (descend_limit s)
  exact (tendsto_const_nhds.mul ht).congr fun n => (h.eval b _ (descend_mem hs n)).symm

def readout (h : Nested ν X A) (p : α) : Packet :=
  (⟨X p,h.bound p⟩,⟨vertical A p,vertical_mem A p⟩)

theorem readout_meas : Measurable h.readout :=
  h.coord.subtype_mk.prodMk h.vertical_meas.subtype_mk

theorem realizes : ∃ μ : Measure Packet, IsFiniteMeasure μ ∧ Tails μ := by
  let m := ν.restrict (vertical A ⁻¹' Ioi 0)
  have h0 : (0:ℝ) ∈ Ico 0 4 := ⟨le_rfl,by norm_num⟩
  have : IsFiniteMeasure m :=
    isFiniteMeasure_restrict.mpr (by rw [h.size_above h0]; exact ENNReal.ofReal_ne_top)
  refine ⟨m.map h.readout,Measure.isFiniteMeasure_map _ _,fun b => ?_,fun b s hs => ?_⟩
  · rw [integral_map h.readout_meas.aemeasurable (by fun_prop),←cut_zero]
    exact h.eval_above b h0
  · let f := fun p : Packet => if s < p.2.val then p.1.val^b else 0
    have hm : Measurable f :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    rw [integral_map h.readout_meas.aemeasurable hm.aestronglyMeasurable,cut_eq (Ioo_subset_Icc_self hs)]
    have e : (fun p => f (h.readout p)) =
        (vertical A ⁻¹' Ioi s).indicator (fun p => X p^b) := by
      funext p
      simp [f,readout,indicator]
    change (∫ p, f (h.readout p) ∂m) = _
    rw [e,integral_indicator (h.vertical_meas measurableSet_Ioi)]
    unfold m
    rw [Measure.restrict_restrict_of_subset (preimage_mono (Ioi_subset_Ioi hs.1.le)),
      h.eval_above b (Ioo_subset_Ico_self hs)]

theorem interior (m : ℕ) : Interior m := by
  obtain ⟨μ,hμ,ht⟩ := h.realizes
  exact ht.moments.interior m
end Nested
end Lag
