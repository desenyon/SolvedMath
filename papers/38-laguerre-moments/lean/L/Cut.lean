module
public import L.Exchange
public import L.Layer
@[expose] public section
noncomputable section
namespace Lag
open MeasureTheory
open Set hiding pi
open Real (pi)

theorem cut_swap {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ → ℝ) (g : α → ℝ) (hg : Measurable g) (hr : ∀ x, g x ∈ Icc 0 4)
    (i : ℕ) (hf : Integrable (fun z : α × ℝ => z.2^i * f z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 4)))) :
    (∫ x, ∫ s in (0:ℝ)..g x, s^i * f x s ∂volume ∂μ) =
    ∫ s in Ioo (0:ℝ) 4, s^i * ∫ x, (if s < g x then f x s else 0) ∂μ := by
  let H := fun x s => s^i * (if s < g x then f x s else 0)
  have hi : Integrable (Function.uncurry H) (μ.prod (volume.restrict (Ioo (0:ℝ) 4))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hm : MeasurableSet {z : α × ℝ | z.2 < g z.1} :=
      measurableSet_lt measurable_snd (hg.comp measurable_fst)
    refine (hf.indicator hm).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [H,Function.uncurry,indicator,mem_ofPred_eq,mul_ite,mul_zero]
  have e (x) : (∫ s in (0:ℝ)..g x, s^i * f x s) = ∫ s in Ioo (0:ℝ) 4, H x s := by
    have he : H x = (Iio (g x)).indicator (fun s => s^i * f x s) := by
      ext s
      simp only [H,indicator,mem_Iio,mul_ite,mul_zero]
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioo,min_eq_left (hr x).2,intervalIntegral.integral_of_le (hr x).1,
      integral_Ioc_eq_integral_Ioo]
  simp_rw [e]
  rw [integral_integral_swap hi]
  simp only [H,integral_const_mul]

def tailTest (b : ℕ) (s : ℝ) :=
  mean (fun x => if s < edge x then slice b 0 x s else 0)

theorem edge_swap (i b : ℕ) :
    mean (fun x => layer (i+1) b 0 x) =
    ((i:ℝ)+1) * ∫ s in Ioo (0:ℝ) 4, s^i * tailTest b s := by
  have hc : Continuous (fun z : ℝ × ℝ => z.2^i * slice b 0 z.1 z.2) :=
    (continuous_snd.pow _).mul (slice_ct b 0)
  have h := cut_swap angles (slice b 0) edge (by unfold edge;fun_prop)
    edge_range i (rect_integrable hc)
  simp only [mean,layer,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*pi by positivity),
    integral_const_mul,tailTest]
  unfold angles at h
  rw [h,mul_div_assoc]
  simp only [←mul_div_assoc,integral_div]

theorem packet_swap {μ : Measure Packet} [IsFiniteMeasure μ] (i b : ℕ) :
    (∫ p, p.1.val^b * p.2.val^(i+1) ∂μ) =
    ((i:ℝ)+1) * ∫ s in Ioo (0:ℝ) 4, s^i * ∫ p, (if s < p.2.val then p.1.val^b else 0) ∂μ := by
  have hc : Continuous (fun z : Packet × ℝ => z.2^i * z.1.1.val^b) := by fun_prop
  have hi : Integrable (fun z : Packet × ℝ => z.2^i * z.1.1.val^b)
      (μ.prod (volume.restrict (Ioc (0:ℝ) 4))) := by
    have h := (hc.continuousOn.integrableOn_compact
      (μ:=μ.prod volume) (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ)) (b:=4)))).mono_set
      (show (univ : Set Packet) ×ˢ Ioc 0 4 ⊆ univ ×ˢ Icc 0 4 from
        fun _ h => ⟨h.1,Ioc_subset_Icc_self h.2⟩)
    rwa [IntegrableOn,←Measure.prod_restrict,Measure.restrict_univ] at h
  rw [←cut_swap μ (fun p _ => p.1.val^b) (fun p => p.2.val)
    (by fun_prop) (fun p => p.2.property) i hi,←integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [intervalIntegral.integral_mul_const,integral_pow,zero_pow (Nat.succ_ne_zero i),sub_zero]
  have hp : 0 < (i:ℝ)+1 := by positivity
  field_simp
end Lag
