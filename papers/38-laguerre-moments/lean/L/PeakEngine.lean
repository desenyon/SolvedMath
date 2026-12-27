module
public import L.Inner
@[expose] public section
namespace Lag.Pack
open Cert
def expStep (z : Box) (i : ℕ) : ℕ → Box
  | 0 => wide 2
  | n+1 => num 1+frac 1 (i+1)*(z*expStep z (i+1) n)

def squareUp (z : Box) : ℕ → Box
  | 0 => z
  | n+1 => let f := squareUp z n; f*f

def expNeg (a : Box) := squareUp (expStep (-a*fixed 1 32) 0 16) 5
def tiny : Box := Ball.bump 0 16
def shadeB (d C : Box) := num 1+d*d-num 2*d*C
def heartB (d ad C S : Box) := (num 1-d*d-num 2*ad*S)/shadeB d C
def baseB (q d C S : Box) :=
  q*(num 2*d-C*(num 1+d*d)-S*shadeB d C)+S*(num 1-d*d)
def rateB (p q d C S T : Box) := (T-q*p*S)*shadeB d C/baseB q d C S

def prepare (far : Bool) (a : Box) (C S : DB) : Box × DB × DB :=
  if far then
    let p := heartB tiny tiny C.v S.v
    (p,⟨tiny,tiny⟩,⟨a,Ball.bump (fixed 1 16*a) (scale/512)⟩)
  else
    let d := expNeg a
    let q := num 1/a
    let p := heartB d (a*d) C.v S.v
    let W := rateB p q d C.v S.v (-S.w)
    (p,⟨d,d*W⟩,⟨q,q*q*W⟩)

def underSum (a b : Box) (n : ℕ) := a.ok && b.ok && decide (a.size+b.size ≤ scale*n)
def sizeTest (z : CB) (w : DB) :=
  underSum z.a.v (w*z.b).v 13 && underSum z.a.v z.b.v 14 &&
    underSum z.a.w (w*z.b).w 4 && underSum z.a.w z.b.w 4

abbrev Stack := DB × DB × DB
def spin (z : CB) (w x : DB) (o : Bool) (i : ℕ) (r : Stack) : Stack :=
  let d := frac 1 ((2*i+1)*(2*i+2))
  let k := if o then frac 1 (2*i+1) else num 1
  (D.fix k-times d (x*r.1),times d (r.1+z.a*r.2.1-w*z.b*r.2.2),
    times d (z.b*r.2.1+z.a*r.2.2))
def roll (z : CB) (w x : DB) (o : Bool) (i : ℕ) : ℕ → Stack
  | 0 => (lump 4,lump 4,lump 4)
  | n+1 => spin z w x o i (roll z w x o (i+1) n)
def rolled (z : CB) (w x : DB) (o : Bool) : CB :=
  let r := roll z w x o 0 12
  ⟨r.2.1,r.2.2⟩

def combineB (w A E B F S : DB) (z c s : CB) :=
  let g := Cx.times w z s
  Cx.times w (Cx.real A+Cx.act E z) (c+g) +
    Cx.times w (Cx.real B+Cx.act F z) (c-g) + Cx.real ((E-F)*S)

def parcelB (w x d q C S : DB) (dl z : CB) :=
  let h := D.fix (num 1)+d*d-D.fix (num 2)*d*C
  let A := (d-C-q*x*S)/h
  let E := (q*(d-C)+S)/h
  let B := d*(D.fix (num 1)-d*A)
  let F := d*(q-d*E)
  combineB w A E B F S dl (rolled z w x false) (rolled z w x true)

def preTilt (p x t : Box) : CB :=
  ⟨-D.fix (p*fixed 1 16)*xBox x*D.fix (num 1-t),D.fix (num 1)⟩
def wingFrame (p x t : Box) : CB :=
  let k := D.fix (p*fixed 1 16)
  ⟨D.fix (num 1)+k*k*xBox x*D.fix (num 1-t),-D.fix (p*fixed 1 8)⟩

def peakB (p x t : Box) (d q C S : DB) : Bool × CB × CB × CB :=
  let w := times t (xBox x)
  let dl := preTilt p x t
  let z := Cx.times w dl dl
  let bp := parcelB w (xBox x) d q C S dl z
  let re := D.fix (num 1)+q*dl.a
  let B := Cx.over (Cx.times w bp (Cx.mk re (-q))) (re*re+w*q*q)
  let L := Cx.times w B (wingFrame p x t)
  let H := Cx.real (D.fix (num 2))-Cx.act (xBox x*D.fix (num 1-t)) L
  (sizeTest z w,L,H,Cx.times w L H)

def summit (far : Bool) (a x t : Box) (h : Hint) :=
  let C := (dd 0 (xBox x) false 0 12).1
  let S := (dd 0 (xBox x) true 0 12).1
  let m := prepare far a C S
  let r := peakB m.1 x t m.2.1 m.2.2 C S
  let V := fixed 5 4+fixed 5 2*t*(num 1-t)
  r.1 && gate (num 1) x t 0 (m.1*fixed 1 8) V r.2.1 r.2.2.1 r.2.2.2 h

def pass (far : Bool) (a b c : Pane) (h : Hint) :=
  legal c h && summit far (a.enc 1) (b.enc 22) (c.enc 28) h

noncomputable section
def Zoned (far : Bool) (u x t : ℝ) :=
  ∃ a b c h, Pane.Has a u ∧ Pane.Has b x ∧ Pane.Has c t ∧ pass far a b c h = true
theorem passed {far : Bool} (a b c : Pane) (h : Hint) (hc : pass far a b c h = true) :
    Covers (Zoned far) a b c := fun _ _ _ ha hb ht => ⟨a,b,c,h,ha,hb,ht,hc⟩
end
end Lag.Pack
