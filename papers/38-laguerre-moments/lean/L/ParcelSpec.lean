module
public import L.RollSpec
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Wide

theorem Pair.add {s : ℕ → ℝ} {a b : CB} {x y : CR} (ha : Pair s a x) (hb : Pair s b y) :
    Pair s (a+b) (x+y) := ⟨ha.1.add hb.1,ha.2.add hb.2⟩
theorem pair_of {s : ℕ → ℝ} {a b : DB} {x y : DR} (ha : Dual s a x) (hb : Dual s b y) :
    Pair s ⟨a,b⟩ ⟨x,y⟩ := ⟨ha,hb⟩

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem Pair.over {a : CB} {x : CR} {c : DB} {r : DR} (ha : Pair s a x) (hc : Dual s c r) :
    Pair s (Cx.over a c) (Cx.over x r) := ⟨ha.1.div hs hc,ha.2.div hs hc⟩

theorem combine_rep {w A E B F S : DR} {z c d : CR}
    {k a e b f g : DB} {m n h : CB}
    (hw : Dual s k w) (hA : Dual s a A) (hE : Dual s e E)
    (hB : Dual s b B) (hF : Dual s f F) (hS : Dual s g S)
    (hz : Pair s m z) (hc : Pair s n c) (hd : Pair s h d) :
    Pair s (combineB k a e b f g m n h) (combine w A E B F S z c d) := by
  have hg := Pair.times hs hw hz hd
  have hl := (Pair.real hs hA).add (Pair.act hs hE hz)
  have hr := (Pair.real hs hB).add (Pair.act hs hF hz)
  exact ((Pair.times hs hw hl (hc.add hg)).add (Pair.times hs hw hr (hc.sub hg))).add
    (Pair.real hs ((hE.sub hF).mul hs hS))

variable {a b e : Box} {p x t : ℝ} (ha : Rep s a p) (hb : Rep s b x) (he : Rep s e t)
include ha hb he
theorem tilt_spec : Pair s (preTilt a b e) (tiltJet p x t) ∧
    Pair s (wingFrame a b e) (frame p x t) := by
  have h₁ : Rep s (fixed 1 16) (1/16) := by
    simpa using rep_fixed hs (m:=1) (n:=16) (by decide) (by decide)
  have h₂ : Rep s (fixed 1 8) (1/8) := by
    simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)
  have hk := Dual.fix hs (ha.mul hs h₁)
  have hm := Dual.fix hs (ha.mul hs h₂)
  have hx : Dual s (xBox b) (xb x) := ⟨hb,two_rep hs⟩
  have hv := Dual.fix hs ((one_rep hs).sub he)
  have ho := Dual.fix hs (one_rep hs)
  exact ⟨pair_of (((hk.neg hs).mul hs hx).mul hs hv) ho,
    pair_of (ho.add (((hk.mul hs hk).mul hs hx).mul hs hv)) (hm.neg hs)⟩

omit ha hb he in
theorem packet_rep {W X D Q U V : DB} {q d C S : DR} {z dl : CB}
    (hw : Dual s W (xb x*Cert.D.fix t)) (hx : Dual s X (xb x))
    (hd : Dual s D d) (hq : Dual s Q q) (hc : Dual s U C) (hv : Dual s V S)
    (hz : Pair s z (deltaJet p x t)) (hl : Pair s dl (tiltJet p x t))
    (ht : SmallTri (deltaJet p x t).a (deltaJet p x t).b (xb x*Cert.D.fix t) (xb x)) :
    Pair s (parcelB W X D Q U V dl z) (parcel p x t d q C S) := by
  have ho := Dual.fix hs (one_rep hs)
  have hh := (ho.add (hd.mul hs hd)).sub (((Dual.fix hs (two_rep hs)).mul hs hd).mul hs hc)
  have hA := ((hd.sub hc).sub ((hq.mul hs hx).mul hs hv)).div hs hh
  have hE := ((hq.mul hs (hd.sub hc)).add hv).div hs hh
  have hB := hd.mul hs (ho.sub (hd.mul hs hA))
  have hF := hd.mul hs (hq.sub (hd.mul hs hE))
  exact combine_rep hs hw hA hE hB hF hv hl (rolled_spec hs hz hw hx false ht)
    (rolled_spec hs hz hw hx true ht)
end Lag.Pack
