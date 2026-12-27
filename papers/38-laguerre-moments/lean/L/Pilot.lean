module
public import L.Ascent
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Divided Set

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs
theorem pilot_ok {top : Bool} {a b c d e f : Box} {L H A G R D u x t V : ℝ}
    (hf : Foot top u x t) (hi : ∀ i, 0 < score top u t L H A V i)
    (hl : Rep s a L) (hh : Rep s b H) (ha : Rep s c A) (hg : Rep s d G)
    (hr : Rep s e R) (hd : Rep s f D) (h : pilot top a b c d e f = true) :
    0 < L ∧ 0 < H ∧ Enough t A (u*x*t*G^2) R (u*D) V := by
  have hu := hf.1.1
  have hx := (le_abs_self x).trans hf.bounds.2.1
  have ht := hf.2.2
  cases top <;> simp only [pilot,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true_iff] at h
  · obtain ⟨⟨⟨⟨⟨hl',ha'⟩,hg'⟩,hk'⟩,hr'⟩,hd'⟩ := h
    have h₁ : Rep s (frac 12 1000) (12/1000) := by simpa using rep_frac hs 12 1000 (by decide)
    have h₂ : Rep s (frac 1 25) (1/25) := by simpa using rep_frac hs 1 25 (by decide)
    have h₃ : Rep s (frac 48 1000) (48/1000) := by simpa using rep_frac hs 48 1000 (by decide)
    have h₄ : Rep s (frac 1 1000000) (1/1000000) := by simpa using rep_frac hs 1 1000000 (by decide)
    refine ⟨hl.positive hs hl',hi .face,low_corner hu hx ht (abs_le.mpr ⟨?_,?_⟩)
      (sub_nonneg.mp ((hr.sub h₃).positive hs hr').le) ?_ (hi .weight)
      (sub_pos.mp (hi .inner)) (sub_nonneg.mp ((h₁.sub ha).positive hs ha').le)
      (sub_nonneg.mp (hi .outer).le)⟩
    · linarith [(h₂.add hg).positive hs hk']
    · exact sub_nonneg.mp ((h₂.sub hg).positive hs hg').le
    linarith [(hd.add h₄).positive hs hd']
  obtain ⟨⟨⟨hh',hr'⟩,hk'⟩,hd'⟩ := h
  have h₁ : Rep s (frac 25 1000) (25/1000) := by simpa using rep_frac hs 25 1000 (by decide)
  have h₂ : Rep s (frac 26 1000) (26/1000) := by simpa using rep_frac hs 26 1000 (by decide)
  have h₃ : Rep s (frac 4 10000) (4/10000) := by simpa using rep_frac hs 4 10000 (by decide)
  refine ⟨hi .face,hh.positive hs hh',high_corner hu ht
    (sub_nonneg.mp ((hr.sub h₁).positive hs hr').le)
    (sub_nonneg.mp ((h₂.sub hr).positive hs hk').le) ?_ (hi .weight) (hi .inner)
    (hi .outer).le⟩
  linarith [(hd.add h₃).positive hs hd']

variable {a b e : Box} {u x t : ℝ} (ha : Rep s a u) (hb : Rep s b x) (he : Rep s e t)
include ha hb he

theorem edge_ok {top : Bool} {d f : Box} {r m V : ℝ} {L H Z : CB} {z : CR}
    (hr : Rep s d r) (hm : Rep s f m) (hl : Pair s L z) (hh : Pair s H (complement x t z))
    (hz : Pair s Z (finish u x t r z)) (hf : Foot top u x t)
    (hi : ∀ i, 0 < score top u t z.a.v (complement x t z).a.v (finish u x t r z).a.v V i)
    (hc : edgeGate top a b e d f L H Z = true) :
    appraisal u x t r m V z := by
  have hA := hz.1.1
  have hU := hz.1.2
  have hG := hz.2.1
  have hE := hG.add (hb.mul hs (hz.2.2.add (hr.mul hs hG)))
  have hK := ((ha.mul hs he).mul hs hm)
  have hR := (hK.mul hs hG).sub ((rep_half hs).mul hs (hU.add (hK.mul hs hE)))
  have hT := ((rep_neg hs hm).mul hs hA).sub ((rep_half hs).mul hs
    (hE.sub ((hb.mul hs hm).mul hs hU)))
  have h := pilot_ok hs hf hi hl.1.1 hh.1.1 hA hG hR ((he.mul hs hG).mul hs hT) hc
  refine ⟨h.1,h.2.1,?_⟩
  rw [div_eq_inv_mul _ 2,div_eq_inv_mul _ 2,mul_assoc u t (finish u x t r z).b.v,
    mul_assoc u (t*(finish u x t r z).b.v)]
  simp only [one_div] at h
  exact h.2.2

theorem boundary_ok {top : Bool} (hf : Foot top u x t)
    (hi : ∀ i, 0 < measureAt top i u x t) (hc : boundary top a b e = true) :
    smallRule u x t := by
  unfold boundary at hc
  rw [Bool.and_eq_true_iff] at hc
  obtain ⟨hu,hx,ht⟩ := hf.bounds
  obtain ⟨hr,hj,_,hl,hh,hz⟩ := baseline hs ha hb he hu hx ht hc.1
  have h₂ : Rep s (fixed 1 8) (1/8) := by
    simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)
  have hm := hj.mul hs h₂
  rw [←mul_div_assoc,mul_one] at hm
  exact edge_ok hs ha hb he hr hm hl hh hz hf (V:=costAt u x t) hi hc.2
end Lag.Pack
