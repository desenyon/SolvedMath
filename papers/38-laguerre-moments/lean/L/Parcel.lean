module
public import L.Over
@[expose] public section
noncomputable section
namespace Lag.Wide
open Set Cert

def topA (p b : ℝ) := first (fog p b) (ratioQ p b) (b^2) (Real.cos b) (Real.sinc b)
def topE (p b : ℝ) := next (fog p b) (ratioQ p b) (Real.cos b) (Real.sinc b)
def aimH (d C : DR) := D.fix 1+d*d-D.fix 2*d*C
def aimA (d q x C S : DR) := (d-C-q*x*S)/aimH d C
def aimE (d q C S : DR) := (q*(d-C)+S)/aimH d C
def aimB (d A : DR) := d*(D.fix 1-d*A)
def aimF (d q E : DR) := d*(q-d*E)

def combine (w A E B F S : DR) (z c s : CR) :=
  let g := Cx.times w z s
  Cx.times w (Cx.real A+Cx.act E z) (c+g) +
    Cx.times w (Cx.real B+Cx.act F z) (c-g) + Cx.real ((E-F)*S)

def parcel (p x t : ℝ) (d q C S : DR) :=
  let A := aimA d q (xb x) C S
  let E := aimE d q C S
  let w := xb x*D.fix t
  let z := deltaJet p x t
  combine w A E (aimB d A) (aimF d q E) S (tiltJet p x t)
    (tails z w (xb x) false) (tails z w (xb x) true)

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
  (ha : 0 < meridian p b)

theorem line_mark {l : ℝ} {a e : DR} {z : CR}
    {A E : ℝ → ℝ} {Z : ℝ → ℂ} (ha : Mark b a A) (he : Mark b e E)
    (hz : MarkC b l z Z) : MarkC b l (Cx.real a + Cx.act e z)
    (fun y => line (A y) (E y) (Z y)) :=
  (MarkC.real l ha).add (MarkC.act he hz)

include hp hb ha
theorem parcel_mark (l : ℝ) :
    MarkC b l (parcel p (b^2) (l^2) (dJet p b) (qJet p b) (cosD (b^2)) (sinD (b^2)))
      (fun y => packet (ratioQ p y) (fog p y) p y l) := by
  obtain ⟨hq,hd⟩ := hill_marks hp hb ha
  obtain ⟨hc,hs⟩ := circle_marks hb.1
  have ht := (Mark.const b 1).add (hd.mul hd)
  have hh := ht.sub (((Mark.const b 2).mul hd).mul hc)
  have hn : (aimH (dJet p b) (cosD (b^2))).v ≠ 0 := by
    change shade (fog p b) (cosD (b^2)).v ≠ 0
    rw [←hc.1]
    exact (shine hb _).ne'
  have hA := ((hd.sub hc).sub ((hq.mul (xb_mark b)).mul hs)).div hh hn
  have hE := ((hq.mul (hd.sub hc)).add hs).div hh hn
  have hB := hd.mul ((Mark.const b 1).sub (hd.mul hA))
  have hF := hd.mul (hq.sub (hd.mul hE))
  have hz := tilt_mark p b l
  have hm := leg_mark p b l false
  have hj := leg_mark p b l true
  have hg := hz.mul hj
  have h₁ := (line_mark hA hE hz).mul (hm.add hg)
  have h₂ := (line_mark hB hF hz).mul (hm.sub hg)
  have he := (h₁.add h₂).add (MarkC.real l ((hE.sub hF).mul hs))
  rw [←watt_eq b l] at he
  exact he
end Lag.Wide
