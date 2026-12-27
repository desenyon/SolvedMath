module
public import L.Origin
@[expose] public section
noncomputable section
namespace Lag.Cert
open Divided Lift Pack

def Track (q : ℝ) (z : DR) (f : ℝ → ℝ) := f q = z.v ∧ HasDerivAt f z.w q

namespace Track
variable {q : ℝ} {x y : DR} {f g : ℝ → ℝ}

theorem const (q t : ℝ) : Track q (D.fix t) (fun _ => t) :=
  ⟨rfl,hasDerivAt_const q t⟩
theorem sub (hx : Track q x f) (hy : Track q y g) :
    Track q (x-y) (fun t => f t - g t) :=
  ⟨congrArg₂ (·-·) hx.1 hy.1,hx.2.sub hy.2⟩
theorem add (hx : Track q x f) (hy : Track q y g) :
    Track q (x+y) (fun t => f t + g t) :=
  ⟨congrArg₂ (·+·) hx.1 hy.1,hx.2.add hy.2⟩
theorem neg (hx : Track q x f) : Track q (-x) (fun t => -f t) :=
  ⟨congrArg Neg.neg hx.1,hx.2.neg⟩
theorem mul (hx : Track q x f) (hy : Track q y g) :
    Track q (x*y) (fun t => f t * g t) := by
  have h := hx.2.mul hy.2
  rw [hx.1,hy.1] at h
  exact ⟨congrArg₂ (·*·) hx.1 hy.1,h⟩

theorem wave (hx : Track q x f) (hy : Track q y g) :
    Track q (waveS x y) (fun t => sine (f t) (g t)) := by
  have h := (split_rate (dir_rate hx.2 hy.2 0 1)).1
  rw [hx.1,hy.1] at h
  exact ⟨congrArg₂ sine hx.1 hy.1,h⟩

theorem ratios (hx : Track q x f) (hy : Track q y g) (hn : dc x.v y.v ≠ 0) :
    Track q (coefS x y/coefC x y) (fun t => alpha (f t) (g t)) ∧
    Track q (waveS x y/coefC x y) (fun t => beta (f t) (g t)) := by
  have h := gradient hx.2 hy.2 (by rwa [hx.1,hy.1])
  rw [hx.1,hy.1] at h
  exact ⟨⟨congrArg₂ alpha hx.1 hy.1,h.1⟩,⟨congrArg₂ beta hx.1 hy.1,h.2⟩⟩

theorem unit (hx : Track q x f) : HasDerivAt f (1*x.w) q := by rw [one_mul];exact hx.2
theorem strip {u c w j r : DR} {U X C W J R : ℝ → ℝ}
    (hu : Track q u U) (hx : Track q x X) (hc : Track q c C)
    (hw : Track q w W) (hj : Track q j J) (hr : Track q r R) :
    Track q (residualJet u x c w j r).a (fun y => (run (U y) (X y) (C y) (W y) (J y) (R y)).2.1) ∧
    Track q (residualJet u x c w j r).b (fun y => (run (U y) (X y) (C y) (W y) (J y) (R y)).2.2) := by
  have h := run_rate hu.unit hx.unit hc.unit hw.unit hj.unit hr.unit
  rw [hu.1,hx.1,hc.1,hw.1,hj.1,hr.1,one_smul] at h
  obtain ⟨h₁,h₂⟩ := split_rate (split_rate h).2
  exact ⟨⟨by simp only [hu.1,hx.1,hc.1,hw.1,hj.1,hr.1,residualJet],h₁⟩,
    ⟨by simp only [hu.1,hx.1,hc.1,hw.1,hj.1,hr.1,residualJet],h₂⟩⟩
end Track

abbrev Bundle (R : Type) := R × R × R × R

def sweep (u x t : DR) : Bundle DR :=
  let j := coefS u x/coefC u x
  let r := waveS u x/coefC u x
  let k := j*D.fix (1/16)
  let d := x*(D.fix 1-t)
  let w := x*t
  let y := residualJet u x (D.fix 1-k*d) w j r
  let f : CR := ⟨D.fix 1+u*k*k*d,-(j*D.fix (1/8))⟩
  let L := Cx.times (w*u) f y
  let H := Cx.real (D.fix 2)-Cx.act d L
  let Z := Cx.times (w*u) L H
  let V := u*D.fix (1/16)+D.fix 3*waveS u x+D.fix (5/2)*t*(D.fix 1-t)
  (L.a,H.a,Z.a,V)

theorem sweep_track {q : ℝ} {u x t : DR} {U X T : ℝ → ℝ}
    (hu : Track q u U) (hx : Track q x X) (ht : Track q t T) (hn : dc u.v x.v ≠ 0) :
    let b := sweep u x t
    Track q b.1 (fun y => leftAt (U y) (X y) (T y)) ∧
    Track q b.2.1 (fun y => rightAt (U y) (X y) (T y)) ∧
    Track q b.2.2.1 (fun y => realAt (U y) (X y) (T y)) ∧
    Track q b.2.2.2 (fun y => costAt (U y) (X y) (T y)) := by
  obtain ⟨hj,hr⟩ := hu.ratios hx hn
  have hk := hj.mul (Track.const q (1/16))
  have hd := hx.mul ((Track.const q 1).sub ht)
  have hw := hx.mul ht
  obtain ⟨hP,hQ⟩ := Track.strip hu hx ((Track.const q 1).sub (hk.mul hd)) hw hj hr
  have hf := (Track.const q 1).add (((hu.mul hk).mul hk).mul hd)
  have hg := (hj.mul (Track.const q (1/8))).neg
  have ha := hw.mul hu
  have hl := (hf.mul hP).sub ((ha.mul hg).mul hQ)
  have hm := (hg.mul hP).add (hf.mul hQ)
  have hh := (Track.const q 2).sub (hd.mul hl)
  have hi := (Track.const q 0).sub (hd.mul hm)
  have hz := (hl.mul hh).sub ((ha.mul hm).mul hi)
  have hv := ((hu.mul (Track.const q (1/16))).add ((Track.const q 3).mul (hu.wave hx))).add
    (((Track.const q (5/2)).mul ht).mul ((Track.const q 1).sub ht))
  refine ⟨hl,hh,hz,?_⟩
  simp only [sweep,costAt,lowV,div_eq_mul_inv,one_mul] at hv ⊢
  exact hv
end Lag.Cert
