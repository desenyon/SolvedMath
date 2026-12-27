module
public import L.Param
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology MeasureTheory

abbrev PairZ := ℂ × ℂ
def tube (f : PairZ × ℂ → ℂ) (p : PairZ) :=
  ∫ t in (0:ℝ)..1, f (p,t)
def tubeSlope (f : PairZ × ℂ → ℂ) (p : PairZ) (t : ℝ) :=
  (fderiv ℂ f (p,t)).comp (ContinuousLinearMap.inl ℂ PairZ ℂ)
def tubeD (f : PairZ × ℂ → ℂ) (p : PairZ) :=
  ∫ t in (0:ℝ)..1, tubeSlope f p t

variable {f : PairZ × ℂ → ℂ} {p : PairZ}

theorem tube_local (h : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f (p,t)) :
    ∃ u ∈ 𝓝 p, ContinuousOn (Function.uncurry (fun (q : PairZ) (t : ℝ) => f (q,t))) (u ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry (tubeSlope f)) (u ×ˢ Icc 0 1) ∧
      ∀ q ∈ u, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt (fun w => f (w,t)) (tubeSlope f q t) q := by
  let g := fun z : PairZ × ℝ => (z.1,(z.2:ℂ))
  have hg : Continuous g := by unfold g;fun_prop
  have ho : IsOpen {z | AnalyticAt ℂ f z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => AnalyticAt.eventually_analyticAt hz
  obtain ⟨u,hu,he⟩ := narrow (ho.preimage hg) isCompact_Icc (K:=Icc (0:ℝ) 1) (x:=p) h
  have ha : AnalyticOnNhd ℂ f {z | AnalyticAt ℂ f z} := fun _ hz => hz
  refine ⟨u,hu,ha.continuousOn.comp hg.continuousOn he,?_,?_⟩
  · exact (ha.fderiv.continuousOn.comp hg.continuousOn he).clm_comp continuousOn_const
  intro q hq t ht
  have hx : AnalyticAt ℂ f (q,t) := @he (q,t) ⟨hq,ht⟩
  have hl : HasFDerivAt (fun v : PairZ => (v,(t:ℂ))) (ContinuousLinearMap.inl ℂ PairZ ℂ) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const (t:ℂ) q)
  exact hx.differentiableAt.hasFDerivAt.comp q hl

theorem tube_regular (h : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℂ f (p,t)) :
    HasFDerivAt (tube f) (tubeD f p) p ∧ ContinuousAt (tubeD f) p := by
  obtain ⟨u,hu,hf,hg,hd⟩ := tube_local h
  refine ⟨?_,(param_ct zero_le_one hg).continuousAt hu⟩
  obtain ⟨k,hk,hp,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  have hm := hsub.trans interior_subset
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (fun _ hh => ⟨hm hh.1,hh.2⟩))
  have hf' (q) (hq : q ∈ u) := (param_fix hf hq).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have hg' := (param_fix hg (mem_of_mem_nhds hu)).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  unfold tube tubeD
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun (q : PairZ) (t : ℝ) => f (q,t)) (F':=tubeSlope f)
    (bound:=fun _ => C) (mem_interior_iff_mem_nhds.mp hp)
    ?_ (hf' p (mem_of_mem_nhds hu)).1 hg'.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable (μ:=volume) (0:ℝ) 1).1 ?_
  · filter_upwards [hu] with q hq
    exact (hf' q hq).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun q hq => hC (q,t) ⟨hq,Ioc_subset_Icc_self ht⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact fun q hq => hd q (hm hq) t (Ioc_subset_Icc_self ht)
end Lag
