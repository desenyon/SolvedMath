module
public import L.Ribbon
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

def fan (n : ℕ) (s : ℝ) (P : PairZ × ℂ) :=
  P.1.2 * ribbon n s P.1.1 (P.2 * P.1.2)
def correction (n : ℕ) (s : ℝ) := tube (fan n s)
def sideD (n : ℕ) (s : ℝ) (P : PairZ) := tubeD (fan n s) P (1,0)

variable {s : ℝ} {z v : ℂ}

theorem focus_an (s : ℝ) (hz : z.im ∈ Ico 0 Real.pi) : AnalyticAt ℂ (focus s) z :=
  (((dslope_entire differentiable_cosh 0).analyticAt z).sub
    (analyticAt_const.mul ((dslope_entire kernelZ_diff 0).analyticAt z))).div
      (kernelZ_diff.analyticAt z) (kernelZ_ne hz)

theorem root_slit_ne {w : ℂ} (hw : w ∈ slitPlane) : w.sqrt ≠ 0 := by
  intro e
  apply slitPlane_ne_zero hw
  rw [←Cert.sqrt_square w,e];norm_num

theorem ribbon_an (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hz : (f x).im ∈ Ico 0 Real.pi) (hc : cover s (f x) (g x) ∈ slitPlane) :
    AnalyticAt ℂ (fun y => ribbon n s (f y) (g y)) x := by
  have h := hg.mul ((differentiable_sinh.analyticAt (f x)).comp hf)
  have ha : AnalyticAt ℂ (fun y => cover s (f y) (g y)) x :=
    analyticAt_const.sub ((analyticAt_const.add h).pow 2)
  have hb : AnalyticAt ℂ (fun y => coord s (f y) (g y)) x :=
    ((focus_an s hz).comp hf).sub (hg.mul (analyticAt_const.add h))
  exact (analyticAt_const.mul (hb.pow n)).div
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hc).comp (f:=fun y => cover s (f y) (g y)) ha) (root_slit_ne hc)

variable (n : ℕ) (hz : z.im ∈ Ico 0 Real.pi)
  (hc : ∀ t ∈ Icc (0:ℝ) 1, cover s z (t*v) ∈ slitPlane)
include hz hc

theorem fan_reg :
    HasFDerivAt (correction n s) (tubeD (fan n s) (z,v)) (z,v) ∧
    ContinuousAt (tubeD (fan n s)) (z,v) := by
  apply tube_regular
  intro t ht
  have hf : AnalyticAt ℂ (fun P : PairZ × ℂ => P.1.1) ((z,v),↑t) :=
    analyticAt_fst.comp analyticAt_fst
  have hg : AnalyticAt ℂ (fun P : PairZ × ℂ => P.1.2) ((z,v),↑t) :=
    analyticAt_snd.comp analyticAt_fst
  exact hg.mul (ribbon_an n hf (analyticAt_snd.mul hg) hz (hc t ht))

theorem corr_v : HasDerivAt (fun h => correction n s (z,h)) (ribbon n s z v) v := by
  have he : (fun h => correction n s (z,h)) = directInt 0 (ribbon n s z) := by
    funext h;simp [correction,fan,tube,directInt,track]
  rw [he]
  apply direct_deriv (S:=(cover s z) ⁻¹' slitPlane)
    (isOpen_slitPlane.preimage (show Continuous (cover s z) by unfold cover rayPoint;fun_prop))
  · intro w hw
    exact (ribbon_an n (f:=fun _ : ℂ => z) (g:=id) (x:=w) analyticAt_const
      analyticAt_id hz hw).differentiableAt.differentiableWithinAt
  intro t ht
  simpa [track] using hc t ht

theorem fan_expand (a b : ℂ) :
    tubeD (fan n s) (z,v) (a,b) = a * sideD n s (z,v) + b * ribbon n s z v := by
  have he : tubeD (fan n s) (z,v) (0,1) = ribbon n s z v :=
    ((fan_reg n hz hc).1.comp_hasDerivAt v
      (HasDerivAt.prodMk (hasDerivAt_const v z) (hasDerivAt_id' v))).unique (corr_v n hz hc)
  rw [show (a,b) = a • ((1,0):PairZ) + b • ((0,1):PairZ) by ext <;> simp,
    map_add,map_smul,map_smul,he]
  rfl
end Lag
