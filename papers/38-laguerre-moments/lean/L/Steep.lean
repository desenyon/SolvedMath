module
public import L.Ramps
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
namespace Lag.Pack
open Set Cert Real

def pace (top : Bool) : ℝ := if top then -(1/8) else 1/8
def timeAt (top : Bool) (v : ℝ) := (if top then 1 else 0)+v*pace top

def Foot (top : Bool) (u x t : ℝ) := u ∈ Icc (0:ℝ) (9/128) ∧ x ∈ Icc (979/100) (π^2) ∧
  t ∈ (if top then Icc (255/256:ℝ) 1 else Icc (0:ℝ) (1/256))

theorem Foot.time {top : Bool} {u x v : ℝ} (hu : u ∈ Icc (0:ℝ) (9/128))
    (hx : x ∈ Icc (979/100) (π^2)) (hv : v ∈ Icc (0:ℝ) (1/32)) :
    Foot top u x (timeAt top v) := by
  refine ⟨hu,hx,?_⟩
  cases top <;> simp [timeAt,pace] <;> constructor <;> linarith [hv.1,hv.2]

theorem Foot.grid {top : Bool} {u x t : ℝ} (h : Foot top u x t) :
    edgeU.Has u ∧ edgeX.Has x ∧ (edgeT top).Has t := by
  obtain ⟨hu,hx,ht⟩ := h
  refine ⟨?_,?_,?_⟩
  · norm_num [edgeU,Pane.Has,scale]
    constructor <;> linarith [hu.1,hu.2]
  · norm_num [edgeX,Pane.Has,scale]
    constructor <;> linarith [hx.1,hx.2,pi_limit]
  cases top <;> norm_num [edgeT,Pane.Has,scale] at ht ⊢ <;>
    constructor <;> linarith [ht.1,ht.2]

theorem Foot.bounds {top : Bool} {u x t : ℝ} (h : Foot top u x t) :
    |u| ≤ 9 ∧ |x| ≤ 10 ∧ |t| ≤ 1 := by
  obtain ⟨hu,hx,ht⟩ := h
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith [hu.1,hu.2]
  · constructor <;> linarith [hx.1,hx.2,pi_limit]
  cases top <;> norm_num at ht <;> constructor <;> linarith [ht.1,ht.2]

def Steep (f : ℝ → ℝ → ℝ → ℝ) (top : Bool) (u x v : ℝ) :=
  (∃ r, 0 < r ∧ HasDerivAt (fun q => f q x (timeAt top v)) r u) ∧
  (∃ r, 0 < r ∧ HasDerivAt (fun q => f u (π^2-q) (timeAt top v)) r (π^2-x)) ∧
  (∃ r, 0 < r ∧ HasDerivAt (fun q => f u x (timeAt top q)) r v)

theorem ascends {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ y ∈ Icc (0:ℝ) a, ∃ r, 0 < r ∧ HasDerivAt f r y) :
    StrictMonoOn f (Icc 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 a)
  · intro y hy
    obtain ⟨_,_,he⟩ := h y hy
    exact he.continuousAt.continuousWithinAt
  intro y hy
  obtain ⟨r,hr,he⟩ := h y (interior_subset hy)
  rwa [he.deriv]

theorem corner_ascent {f : ℝ → ℝ → ℝ → ℝ} {top : Bool} {u x t : ℝ}
    (ho : f 0 (π^2) (timeAt top 0) = 0)
    (hf : Foot top u x t) (hx : x < π^2)
    (h : ∀ a b v, Foot top a b (timeAt top v) → Steep f top a b v) :
    0 < f u x t := by
  obtain ⟨hu,hx',ht⟩ := hf
  obtain ⟨v,hv,he⟩ : ∃ v ∈ Icc (0:ℝ) (1/32), t = timeAt top v := by
    cases top
    · refine ⟨8*t,?_,?_⟩ <;> norm_num [timeAt,pace] at ht ⊢ <;>
        first | ring1 | constructor <;> linarith [ht.1,ht.2]
    refine ⟨8*(1-t),?_,?_⟩ <;> norm_num [timeAt,pace] at ht ⊢ <;>
      first | ring1 | constructor <;> linarith [ht.1,ht.2]
  subst t
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) (1/32) := by norm_num
  have h₁ : StrictMonoOn (fun q => f 0 (π^2-q) (timeAt top 0)) (Icc 0 (π^2-x)) := by
    apply ascends
    intro q hq
    have hb : π^2-q ∈ Icc (979/100) (π^2) := by constructor <;> linarith [hx'.1,hq.1,hq.2]
    have he := (h 0 (π^2-q) 0 (Foot.time (by norm_num) hb h0)).2.1
    rwa [sub_sub_cancel] at he
  have h₂ : StrictMonoOn (fun q => f q x (timeAt top 0)) (Icc 0 u) := by
    apply ascends
    intro q hq
    exact (h q x 0 (Foot.time ⟨hq.1,hq.2.trans hu.2⟩ hx' h0)).1
  have h₃ : StrictMonoOn (fun q => f u x (timeAt top q)) (Icc 0 v) := by
    apply ascends
    intro q hq
    exact (h u x q (Foot.time hu hx' ⟨hq.1,hq.2.trans hv.2⟩)).2.2
  have hp := sub_pos.mpr hx
  have ha := h₁ (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp
  simp only [sub_zero,sub_sub_cancel,ho] at ha
  exact (ha.trans_le (h₂.monotoneOn (left_mem_Icc.mpr hu.1)
    (right_mem_Icc.mpr hu.1) hu.1)).trans_le
      (h₃.monotoneOn (left_mem_Icc.mpr hv.1) (right_mem_Icc.mpr hv.1) hv.1)
end Lag.Pack
