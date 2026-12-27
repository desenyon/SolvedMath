module
public import L.Scan
public import L.Corner
@[expose] public section
namespace Lag.Pack
open Cert Divided

inductive Index
  | face | weight | inner | outer

def slopes (top : Bool) (u t L H A V : Box) :=
  V.green && if top then
    L.green && A.green && (frac 5 100*A-frac 44 10000*V-frac 1 1000*u).green
  else
    H.green && (A-(frac 19 1000*u+frac 94 100*t)).green && (frac 4 9*V-A).green

def rising (top : Bool) (u x t : DB) :=
  let (ok,L,H,A,V) := scan u x t
  ok && slopes top u.w t.w L.w H.w A.w V.w

noncomputable section

def score (top : Bool) (u t L H A V : ℝ) : Index → ℝ
  | .face => if top then L else H
  | .weight => V
  | .inner => if top then A else A-(19/1000*u+94/100*t)
  | .outer => if top then 5/100*A-44/10000*V-1/1000*u else 4/9*V-A

def measureAt (top : Bool) (i : Index) (u x t : ℝ) :=
  score top u t (leftAt u x t) (rightAt u x t) (realAt u x t) (costAt u x t) i

def slopeAt (top : Bool) (i : Index) (u x t : DR) :=
  let (L,H,A,V) := sweep u x t
  score top u.w t.w L.w H.w A.w V.w i

theorem track_signal (top : Bool) (i : Index) {q : ℝ} {u x t : DR} {U X T : ℝ → ℝ}
    (hu : Track q u U) (hx : Track q x X) (ht : Track q t T) (hn : dc u.v x.v ≠ 0) :
    HasDerivAt (fun y => measureAt top i (U y) (X y) (T y)) (slopeAt top i u x t) q := by
  obtain ⟨hl,hh,ha,hv⟩ := sweep_track hu hx ht hn
  cases i with
  | face => cases top
            · exact hh.2
            exact hl.2
  | weight => exact hv.2
  | inner =>
    cases top
    · exact ha.2.sub ((hu.2.const_mul (19/1000)).add (ht.2.const_mul (94/100)))
    exact ha.2
  | outer =>
    cases top
    · exact (hv.2.const_mul (4/9)).sub ha.2
    exact ((ha.2.const_mul (5/100)).sub (hv.2.const_mul (44/10000))).sub
      (hu.2.const_mul (1/1000))

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem slopes_ok {a b c d e f : Box} {u t L H A V : ℝ} {top : Bool}
    (hu : Rep s a u) (ht : Rep s b t) (hl : Rep s c L) (hh : Rep s d H)
    (ha : Rep s e A) (hv : Rep s f V) (hc : slopes top a b c d e f = true) :
    ∀ i, 0 < score top u t L H A V i := by
  cases top <;> simp only [slopes,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true_iff] at hc
  · have h₁ : Rep s (frac 19 1000) (19/1000) := by simpa using rep_frac hs 19 1000 (by decide)
    have h₂ : Rep s (frac 94 100) (94/100) := by simpa using rep_frac hs 94 100 (by decide)
    have h₃ : Rep s (frac 4 9) (4/9) := by simpa using rep_frac hs 4 9 (by decide)
    intro i
    cases i
    · exact hh.positive hs hc.2.1.1
    · exact hv.positive hs hc.1
    · exact (ha.sub ((h₁.mul hs hu).add (h₂.mul hs ht))).positive hs hc.2.1.2
    exact ((h₃.mul hs hv).sub ha).positive hs hc.2.2
  have h₁ : Rep s (frac 5 100) (5/100) := by simpa using rep_frac hs 5 100 (by decide)
  have h₂ : Rep s (frac 44 10000) (44/10000) := by simpa using rep_frac hs 44 10000 (by decide)
  have h₃ : Rep s (frac 1 1000) (1/1000) := by simpa using rep_frac hs 1 1000 (by decide)
  intro i
  cases i
  · exact hl.positive hs hc.2.1.1
  · exact hv.positive hs hc.1
  · exact ha.positive hs hc.2.1.2
  exact (((h₁.mul hs ha).sub (h₂.mul hs hv)).sub (h₃.mul hs hu)).positive hs hc.2.2

theorem rising_ok {a b e : DB} {u x t : DR} {top : Bool}
    (ha : Dual s a u) (hb : Dual s b x) (he : Dual s e t)
    (h₁ : Good u x) (h₂ : |x.w| ≤ 2) (hc : rising top a b e = true) :
    dc u.v x.v ≠ 0 ∧ ∀ i, 0 < slopeAt top i u x t := by
  dsimp only [rising] at hc
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hn,hL,hH,hA,hV⟩ := scan_spec hs ha hb h₁ h₂ he hp
  exact ⟨hn,slopes_ok hs ha.2 he.2 hL.2 hH.2 hA.2 hV.2 hq⟩
end
end Lag.Pack
