module
public import F.Test
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section
namespace Fixed
open Real MeasureTheory Metric Set
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] {a : K ι}

theorem acts_closed : IsClosed {D | Acts a D} := by
  unfold Acts Good
  simp only [ofPred_forall]
  repeat' apply isClosed_iInter; intro
  apply isClosed_le _ continuous_const
  unfold val edge
  fun_prop

theorem acts_convex : Convex ℝ {D | Acts a D} :=
  fun _ hx _ hy _ _ hc hd _ => (Acts.smul hx hc).add (Acts.smul hy hd)

variable {κ : Type} [Fintype κ]
abbrev Space (κ : Type) := EuclideanSpace ℝ κ

def region (κ : Type) [Fintype κ] := closedBall (0 : Space κ) 2

def projected (v : Space κ) := ∫ z in region κ, |⟪z,v⟫|

theorem projected_eq {v w : Space κ} (h : ‖v‖ = ‖w‖) : projected v = projected w := by
  let e := (ℝ ∙ (v - w))ᗮ.reflection
  have he : e v = w := Submodule.reflection_sub h
  have hpre : e ⁻¹' region κ = region κ := by
    ext x
    simp [region,mem_closedBall]
  have hi := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun z => |⟪z,e v⟫|) (region κ)
  rw [hpre] at hi
  simp only [e.inner_map_map] at hi
  exact he ▸ hi

theorem projected_pos {v : Space κ} (h : ‖v‖ = 1) : 0 < projected v := by
  have hc : Continuous (fun z => |⟪z,v⟫|) := by fun_prop
  have hi : IntegrableOn (fun z => |⟪z,v⟫|) (region κ) volume := hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space κ) 2)
  unfold projected
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => abs_nonneg _) hi]
  let U := Function.support (fun z => |⟪z,v⟫|) ∩ ball (0 : Space κ) 2
  have ho : IsOpen U := hc.isOpen_support.inter isOpen_ball
  have hv : v ∈ U := by
    simp [U, Function.mem_support,inner_self_eq_norm_sq_to_K,h,mem_ball]
  exact (ho.measure_pos volume ⟨v,hv⟩).trans_le
    (measure_mono (inter_subset_inter_right _ ball_subset_closedBall))

theorem projected_mul {v : Space κ} (h : ‖v‖ = 1) (w : Space κ) :
    projected w = ‖w‖ * projected v := by
  rw [projected_eq (v := w) (w := ‖w‖ • v) (by simp [norm_smul,h])]
  simp only [projected,inner_smul_right,abs_mul,abs_norm,integral_const_mul]

set_option maxHeartbeats 800000 in
theorem acts_dist (x : ι → Space κ) : Acts a (fun i j => ‖x i - x j‖) := by
  by_cases hn : ∃ w : Space κ, w ≠ 0
  · obtain ⟨w,hw⟩ := hn
    let v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    let f := fun z : Space κ => fun i j => |⟪z,x i - x j⟫|
    have hc : Continuous f := by unfold f; fun_prop
    have hi : IntegrableOn f (region κ) := hc.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
    have hp : 0 < volume (region κ) := (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 2)).trans_le
      (measure_mono ball_subset_closedBall)
    have hf (z : Space κ) : Acts a (f z) := by
      simp only [f,inner_sub_right]; exact acts_abs _
    have hh : Acts a (⨍ z in region κ, f z) := (acts_convex (a := a)).set_average_mem (f := f) (t := region κ) (μ := volume) acts_closed hp.ne'
      measure_closedBall_lt_top.ne (Filter.Eventually.of_forall hf) hi
    rw [setAverage_eq] at hh
    have he : (∫ z in region κ, f z) = projected v • (fun i j => ‖x i - x j‖) := by
      funext i j
      let L : K ι →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun x => x i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      change L (∫ z in region κ, f z) = projected v * ‖x i - x j‖
      rw [← L.integral_comp_comm hi, mul_comm]
      exact projected_mul hv _
    rw [he,smul_smul] at hh
    have ht : 0 < (volume.real (region κ))⁻¹ * projected v :=
      mul_pos (inv_pos.mpr (ENNReal.toReal_pos hp.ne' measure_closedBall_lt_top.ne)) (projected_pos hv)
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne', one_smul] using hh.smul (inv_pos.mpr ht).le
  · push Not at hn
    simp only [hn,norm_zero]
    exact acts_zero
