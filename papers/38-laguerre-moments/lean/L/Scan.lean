module
public import L.Track
@[expose] public section
namespace Lag.Pack
open Cert Divided Ball

def scan (u x t : DB) : Bool × Bundle DB :=
  let s := dd u x true 0 12
  let h := (dd u x false 0 12).2
  let j := s.2/h
  let r := s.1/h
  let k := times (fixed 1 16) j
  let d := x*(D.fix (num 1)-t)
  let w := x*t
  let c := D.fix (num 1)-k*d
  let y := process u x c w j r 0 36
  let f : CB := ⟨D.fix (num 1)+u*k*k*d,-(times (fixed 1 8) j)⟩
  let L := Cx.times (w*u) f (Cx.mk y.2.1 y.2.2)
  let H := Cx.real (D.fix (num 2))-Cx.act d L
  let Z := Cx.times (w*u) L H
  let V := times (fixed 1 16) u+D.fix (num 3)*s.1+
    D.fix (fixed 5 2)*t*(D.fix (num 1)-t)
  (h.v.green && short u j c r && under w.v 10 && under w.w 2,L.a,H.a,Z.a,V)

noncomputable section

def Represents (s : ℕ → ℝ) (b : Bundle DB) (r : Bundle DR) :=
  Dual s b.1 r.1 ∧ Dual s b.2.1 r.2.1 ∧ Dual s b.2.2.1 r.2.2.1 ∧ Dual s b.2.2.2 r.2.2.2

theorem rep_three {s : ℕ → ℝ} {a b c : CB} {x y z : CR} {v : DB} {w : DR}
    (ha : Pair s a x) (hb : Pair s b y) (hc : Pair s c z) (hd : Dual s v w) :
    Represents s (a.a,b.a,c.a,v) (x.a,y.a,z.a,w) := ⟨ha.1,hb.1,hc.1,hd⟩

variable {s : ℕ → ℝ} (hs : Model keep s)
  {a b e : DB} {u x t : DR}
  (ha : Dual s a u) (hb : Dual s b x)
  (h₁ : Good u x) (h₂ : |x.w| ≤ 2)
include hs ha hb h₁ h₂

omit hb in
theorem scan_bounds {B C W Y : DB} {j c w r : DR}
    (hj : Dual s B j) (hc : Dual s C c) (hw : Dual s W w) (hy : Dual s Y r)
    (h : short a B C Y = true) (hv : under W.v 10 = true) (hd : under W.w 2 = true) :
    quadBound u x c w j r := by
  simp only [short,Bool.and_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hq,ho⟩,hp⟩,hf⟩,hk⟩,hl⟩,hm⟩,hn⟩
  have h' := ha.mul hs hc
  refine ⟨⟨h₁.1,h₁.2.1,?_,?_,?_⟩,⟨h₁.2.2.1.trans (by norm_num),h₂,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simpa using rep_under hs hc.1 hq
  · simpa using rep_under hs hw.1 hv
  · have hr := rep_under hs (h'.1.add h'.1) ho
    rw [←two_mul,abs_mul] at hr
    norm_num at hr
    rw [abs_mul]
    linarith
  · simpa using rep_under hs hc.2 hp
  · simpa using rep_under hs hw.2 hd
  · simpa only [Nat.cast_ofNat] using rep_under hs h'.2 hf
  · simpa using rep_under hs hj.1 hk
  · simpa using rep_under hs hj.2 hl
  · simpa using rep_under hs hy.1 hm
  · simpa using rep_under hs hy.2 hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem scan_spec (he : Dual s e t) (h : (scan a b e).1 = true) :
    dc u.v x.v ≠ 0 ∧ Represents s (scan a b e).2 (sweep u x t) := by
  have hl : Rep s (num 3) 3 := by simpa using rep_num hs 3
  have hg : Rep s (fixed 5 2) (5/2) := by
    simpa using rep_fixed hs (m:=5) (n:=2) (by decide) (by decide)
  dsimp only [scan] at h
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨hh,hc⟩,hw⟩,hd⟩ := h
  obtain ⟨hC,hS,hD⟩ := dd_factors hs ha hb h₁
  have hJ := hD.div hs hC
  have hR := hS.div hs hC
  have hk := kilo hs hJ
  have ho := Dual.fix hs (one_rep hs)
  have hy := ho.sub he
  have hP := hb.mul hs hy
  have hW := hb.mul hs he
  have hK := ho.sub (hk.mul hs hP)
  have hq := scan_bounds hs ha h₁ h₂ hJ hK hW hR hc hw hd
  have hL := residual_spec hs ha hb hK hW hJ hR hq
  have hv := ho.add (((ha.mul hs hk).mul hs hk).mul hs hP)
  have ht := (milli hs hJ).neg hs
  have hA := hW.mul hs ha
  have hZ := Pair.times hs hA (show Pair s ⟨_,_⟩ ⟨_,_⟩ from ⟨hv,ht⟩) hL
  have hB := (Pair.real hs (Dual.fix hs (two_rep hs))).sub (Pair.act hs hP hZ)
  have hV := ((kilo hs ha).add ((Dual.fix hs hl).mul hs hS)).add
    (((Dual.fix hs hg).mul hs he).mul hs hy)
  dsimp only [scan,sweep]
  have hrep := rep_three hZ hB (Pair.times hs hA hZ hB) hV
  refine ⟨(hC.1.positive hs hh).ne',?_⟩
  with_reducible exact hrep
end
end Lag.Pack
