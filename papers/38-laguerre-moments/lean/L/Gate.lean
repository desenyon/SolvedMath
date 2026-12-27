module
public import L.Approve
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Divided Ball
variable {s : ℕ → ℝ} (hs : Model keep s)
  {a b e : Box} {u x t : ℝ} (ha : Rep s a u) (hb : Rep s b x) (he : Rep s e t)
include hs ha hb he

theorem admitted {d f g : Box} {r m V : ℝ} {L H Z : CB} {z : CR} {p : Hint}
    (hr : Rep s d r) (hm : Rep s f m) (hv : Rep s g V)
    (hl : Pair s L z) (hh : Pair s H (complement x t z))
    (hz : Pair s Z (finish u x t r z)) (ht : region t p) (hc : gate a b e d f g L H Z p = true) :
    appraisal u x t r m V z := by
  unfold gate at hc
  simp only [Bool.and_eq_true_iff] at hc
  have hA := hz.1.1
  have hU := hz.1.2
  have hG := hz.2.1
  have hE := hG.add (hb.mul hs (hz.2.2.add (hr.mul hs hG)))
  have hK := ((ha.mul hs he).mul hs hm)
  have hR := (hK.mul hs hG).sub ((rep_half hs).mul hs (hU.add (hK.mul hs hE)))
  have hT := ((rep_neg hs hm).mul hs hA).sub ((rep_half hs).mul hs
    (hE.sub ((hb.mul hs hm).mul hs hU)))
  have hX := ((((ha.mul hs hb).mul hs he).mul hs hG).mul hs hG)
  have hd := (((ha.mul hs he).mul hs hG).mul hs hT)
  have h := approved hs he hA hX hR hd hv ht hc.2
  refine ⟨hl.1.1.positive hs hc.1.1,hh.1.1.positive hs hc.1.2,?_⟩
  rw [sq,←mul_assoc (u*x*t),div_eq_inv_mul _ 2,div_eq_inv_mul _ 2]
  simp only [one_div] at h
  exact h

theorem inspected {p : Hint} (hu : |u| ≤ 9) (hx : |x| ≤ 10) (ht : |t| ≤ 1)
    (hp : region t p) (hc : inspect a b e p = true) : smallRule u x t := by
  unfold inspect at hc
  rw [Bool.and_eq_true_iff] at hc
  obtain ⟨hr,hj,hS,hl,hh,hz⟩ := baseline hs ha hb he hu hx ht hc.1
  have h₁ : Rep s (fixed 1 16) (1/16) := by
    simpa using rep_fixed hs (m:=1) (n:=16) (by decide) (by decide)
  have h₂ : Rep s (fixed 1 8) (1/8) := by
    simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)
  have h₃ : Rep s (fixed 5 2) (5/2) := by
    simpa using rep_fixed hs (m:=5) (n:=2) (by decide) (by decide)
  have h₄ : Rep s (num 3) 3 := by simpa using rep_num hs 3
  have hv := ((ha.mul hs h₁).add (h₄.mul hs hS)).add
    ((h₃.mul hs he).mul hs ((one_rep hs).sub he))
  have hm := hj.mul hs h₂
  rw [←mul_div_assoc,mul_one] at hv hm
  exact admitted hs ha hb he hr hm hv hl hh hz hp hc.2
end Lag.Pack
