module
public import L.Tails
@[expose] public section
noncomputable section
namespace Lag
open Real MeasureTheory
open Set hiding pi

def startAngle (s : ℝ) := arccos (1-s/2)
def cutTrace (b : ℕ) (s : ℝ) := (∫ x in startAngle s..π, slice b 0 x s)/π

theorem mean_even {f : ℝ → ℝ} (h : ∀ x, f (2*π-x) = f x)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    mean f = (∫ x in (0:ℝ)..π, f x)/π := by
  have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  simp_rw [h,sub_zero,show 2*π-π=π by ring] at e
  rw [mean,←intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (2*π)),←e]
  ring

theorem slice_even (b j : ℕ) (x s : ℝ) : slice b j (2*π-x) s = slice b j x s := by
  simp only [slice,level,ray,cos_two_pi_sub]

theorem x_slice (b j : ℕ) (s : ℝ) : Continuous (fun x => slice b j x s) :=
  (slice_ct b j).comp (f:=fun x : ℝ => (x,s)) (continuous_id'.prodMk (continuous_const (y:=s)))

theorem cut_zero (b : ℕ) : cutTrace b 0 = coeffTrace b 0 := by
  rw [cutTrace,←slice_zero,mean_even (fun x => slice_even b 0 x 0)
    (fun _ _ => (x_slice _ _ _).intervalIntegrable _ _)]
  simp [startAngle]

theorem cut_ct (b : ℕ) : Continuous (cutTrace b) := by
  have h : Continuous (Function.uncurry fun s x => slice b 0 x s) :=
    (slice_ct b 0).comp (f:=fun p : ℝ × ℝ => (p.2,p.1)) (continuous_snd.prodMk continuous_fst)
  have g : Continuous startAngle := by unfold startAngle;fun_prop
  unfold cutTrace
  have e (s : ℝ) : (∫ x in startAngle s..π, slice b 0 x s) = -(∫ x in π..startAngle s, slice b 0 x s) := intervalIntegral.integral_symm _ _
  simp_rw [e]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=π) (f:=fun s x => slice b 0 x s) h g).neg.div_const π

theorem edge_start {s x : ℝ} (hs : s ∈ Icc 0 4) (hx : x ∈ Icc 0 π) :
    s < edge x ↔ startAngle s < x := by
  have h : startAngle s ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [←strictAntiOn_cos.lt_iff_gt hx h,startAngle,
    cos_arccos (by linarith [hs.2]) (by linarith [hs.1]),edge]
  constructor <;> intro he <;> linarith

theorem cut_eq {s : ℝ} (hs : s ∈ Icc 0 4) (b : ℕ) : tailTest b s = cutTrace b s := by
  let f := fun x => if s < edge x then slice b 0 x s else 0
  have hi (a c) : IntervalIntegrable f volume a c := by
    have he : MeasurableSet {x | s < edge x} :=
      measurableSet_lt measurable_const (show Measurable edge by unfold edge;fun_prop)
    have e : f = {x | s < edge x}.indicator (fun x => slice b 0 x s) := by
      funext x
      simp [f,indicator]
    rw [e]
    have h := (x_slice b 0 s).intervalIntegrable (μ:=volume) a c
    exact ⟨h.1.integrable.indicator he,h.2.integrable.indicator he⟩
  have hf (x) : f (2*π-x) = f x := by simp only [f,edge,cos_two_pi_sub,slice_even]; rfl
  rw [tailTest,mean_even hf hi,cutTrace,intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_of_le (show startAngle s ≤ π from arccos_le_pi _)]
  have e : (∫ x in Ioc 0 π, f x) =
      ∫ x in Ioc 0 π, (Ioi (startAngle s)).indicator (fun x => slice b 0 x s) x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [f,indicator,mem_Ioi,edge_start hs (Ioc_subset_Icc_self hx)]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioc_inter_Ioi,max_eq_right (show 0 ≤ startAngle s from arccos_nonneg _)] at e
  rw [e]
end Lag
