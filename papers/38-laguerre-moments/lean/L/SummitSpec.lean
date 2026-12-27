module
public import L.ParcelSpec
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Wide

theorem unit_axis (x t : ℝ) : xb x*D.fix t = axis 1 x t 0 := by
  apply D.ext <;> simp [axis,xb]

variable {s : ℕ → ℝ} (hs : Model keep s)
  {a b e : Box} {p x t : ℝ} (ha : Rep s a p) (hb : Rep s b x) (he : Rep s e t)
  {Y Q U V : DB} {q d C S : DR} (hd : Dual s Y d) (hq : Dual s Q q)
  (hc : Dual s U C) (hv : Dual s V S)
include hs ha hb he hd hq hc hv

set_option maxRecDepth 1500 in
set_option maxHeartbeats 95000 in
theorem peak_rep (h : |x| ≤ 10) (ht : (peakB a b e Y Q U V).1 = true) :
    let L := peakJet p x t d q C S
    let R := peakB a b e Y Q U V
    Pair s R.2.1 L ∧ Pair s R.2.2.1 (complement x t L) ∧
      Pair s R.2.2.2 (finish 1 x t 0 L) := by
  dsimp only [peakB] at ht
  obtain ⟨hl,hf⟩ := tilt_spec hs ha hb he
  have hx : Dual s (xBox b) (xb x) := ⟨hb,two_rep hs⟩
  have hw := hx.scaleRight hs he
  have hz := Pair.times hs hw hl hl
  have ht' := test_small hs hz hw (x:=xb x) ht (h.trans (by norm_num)) (by norm_num [xb])
  have hP := packet_rep hs hw hx hd hq hc hv hz hl ht'
  have hr := (Dual.fix hs (one_rep hs)).add (hq.mul hs hl.1)
  have hn := Pair.times hs hw hP (pair_of hr (hq.neg hs))
  have hh := (hr.mul hs hr).add ((hw.mul hs hq).mul hs hq)
  have hL := Pair.times hs hw (hn.over hs hh) hf
  have hD := hx.mul hs (Dual.fix hs ((one_rep hs).sub he))
  have hH := (Pair.real hs (Dual.fix hs (two_rep hs))).sub (Pair.act hs hD hL)
  have ha' := hw
  rw [unit_axis] at ha'
  have hZ := Pair.times hs ha' hL hH
  dsimp only [peakB,peakJet,finish,complement,span]
  with_reducible exact ⟨hL,hH,hZ⟩

theorem pre_gate (hint : Hint) (h : |x| ≤ 10) (hr : region t hint)
    (ht : (peakB a b e Y Q U V).1 = true)
    (hg : let R := peakB a b e Y Q U V
          gate (num 1) b e 0 (a*fixed 1 8) (fixed 5 4+fixed 5 2*e*(num 1-e))
            R.2.1 R.2.2.1 R.2.2.2 hint = true) :
    appraisal 1 x t 0 (p/8) (5/4+5/2*t*(1-t)) (peakJet p x t d q C S) := by
  obtain ⟨hl,hh,hz⟩ := peak_rep hs ha hb he hd hq hc hv h ht
  have h₁ : Rep s (fixed 5 4) (5/4) := by
    simpa using rep_fixed hs (m:=5) (n:=4) (by decide) (by decide)
  have h₂ : Rep s (fixed 5 2) (5/2) := by
    simpa using rep_fixed hs (m:=5) (n:=2) (by decide) (by decide)
  have h₃ : Rep s (fixed 1 8) (1/8) := by
    simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)
  have hV := h₁.add ((h₂.mul hs he).mul hs ((one_rep hs).sub he))
  have hm := ha.mul hs h₃
  rw [←mul_div_assoc,mul_one] at hm
  exact admitted hs (one_rep hs) hb he (rep_zero hs) hm hV hl hh hz hr hg
end Lag.Pack
