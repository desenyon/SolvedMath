module
public import L.Links
public import L.Residuum
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology Layers Divided

def fabric (p l b : ℝ) := Lift.shape (meridian p b) b l
  (alpha ((meridian p b)^2) (b^2)) (beta ((meridian p b)^2) (b^2))

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
include hp hb

theorem fabric_params :
    p = meridian p b * alpha ((meridian p b)^2) (b^2) ∧
    altitude p b = 2*beta ((meridian p b)^2) (b^2) := by
  rw [altitude,ite_eq_right hb.1.ne',←cap_beta _ hb,←absc_alpha _ hb,
    meridian_eq hp (Ioo_subset_Icc_self hb)]
  exact ⟨rfl,rfl⟩

theorem rim_null : 1 + sliceD (altitude p b) p (rim p b) = 0 := by
  have hr := rim_eq hp hb
  rw [surface,cothHalf] at hr
  have hn : rim p b ≠ 0 := fun h =>
    hb.1.ne' (by simpa [rim] using congrArg im h)
  have hg : sinh (rim p b) ≠ 0 := sinh_strip _ hb
  rw [sliceD,kernelZ_eq hn,altitude,ite_eq_right hb.1.ne']
  push_cast
  field_simp at hr ⊢
  linear_combination hr

theorem fabric_eq (l : ℝ) :
    1 + sliceD (altitude p b) p (bow p l b) = ↑(b^2*(1-l^2):ℝ)*fabric p l b := by
  obtain ⟨he,hg⟩ := fabric_params hp hb
  have hr := rim_null hp hb
  unfold rim at hr
  rw [hg] at hr ⊢
  unfold bow fabric
  conv_lhs => arg 2;arg 2;rw [he]
  conv_lhs => arg 2;arg 3;arg 1;arg 2;arg 1;arg 1;rw [he]
  apply Lift.shape_eq _ _ _ _ _ hb.1
  rwa [←he]

omit hp hb
variable {X : Type*} [TopologicalSpace X] {t : X}

theorem meridian_joint {P B : X → ℝ} (hc : ContinuousAt P t) (hd : ContinuousAt B t)
    (hp : P t ∈ Ioo (-1) 1) (hb : B t ∈ Ioo 0 Real.pi) :
    ContinuousAt (fun q => meridian (P q) (B q)) t := by
  have ht := meridian_eq hp (Ioo_subset_Icc_self hb)
  have hq := hc.eventually (isOpen_Ioo.mem_nhds hp)
  have hk := hd.eventually (Icc_mem_nhds hb.1 hb.2)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h : absc x (B t) < P t := (absc_mono (Ioo_subset_Icc_self hb) hx).trans_eq ht
    have hu := (absc_ct_b x _).comp hd
    filter_upwards [hq,hk,Tendsto.eventually_lt hu hc h] with q h₁ h₂ h₃
    exact (absc_mono h₂).lt_iff_lt.mp (h₃.trans_eq (meridian_eq h₁ h₂).symm)
  intro x hx
  have h : P t < absc x (B t) := ht.symm.trans_lt (absc_mono (Ioo_subset_Icc_self hb) hx)
  have hu := (absc_ct_b x _).comp hd
  filter_upwards [hq,hk,Tendsto.eventually_lt hc hu h] with q h₁ h₂ h₃
  exact (absc_mono h₂).lt_iff_lt.mp ((meridian_eq h₁ h₂).trans_lt h₃)

theorem solve_ct {u x : X → ℝ} (hu : ContinuousAt u t) (hx : ContinuousAt x t) (c h : ℝ) :
    ContinuousAt (fun y => solve (u y) 0 0 (x y) c h) t := by
  let f := fun y => make (u y) 0 0 (x y) c h
  have hf : ContinuousAt f t := by
    apply continuousAt_pi.mpr
    intro b
    cases b
    · exact continuousAt_const
    refine continuousAt_const.prodMk (continuousAt_const.prodMk ?_)
    change ContinuousAt (fun y => sh (u y) 0 0 (x y)) t
    apply continuousAt_clm_apply.mpr
    intro z
    change ContinuousAt (fun y => shift (u y) 0 0 (x y) z) t
    unfold shift; fun_prop
  exact (solve_diff 0 (f t)).continuousAt.comp hf

theorem run_ct {u x c w j r : X → ℝ} (hu : ContinuousAt u t) (hx : ContinuousAt x t)
    (hc : ContinuousAt c t) (hw : ContinuousAt w t) (hj : ContinuousAt j t) (hr : ContinuousAt r t) :
    ContinuousAt (fun y => Lift.run (u y) (x y) (c y) (w y) (j y) (r y)) t := by
  let f := fun y => Lift.seed (u y) (x y) (c y) (w y) (j y) (r y)
  have hf : ContinuousAt f t := by
    apply continuousAt_pi.mpr
    intro b
    unfold f Lift.seed
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_)
    · cases b <;> simp <;> fun_prop
    · cases b <;> simp <;> fun_prop
    apply continuousAt_clm_apply.mpr
    intro z
    change ContinuousAt (fun y => Lift.block b (u y) (x y) (c y) (w y) z) t
    cases b <;> simp [Lift.block] <;> fun_prop
  exact (solve_diff 0 (f t)).continuousAt.comp hf
end Lag
