module
public import L.Baseline
@[expose] public section
namespace Lag.Pack
open Cert

inductive Hint
| down (h v : ℕ)
| up (r u : ℕ)

def valueAt (n : ℕ) := frac n 1024
def weight1 (c d : Box) := c*c*c+d*d*d
def weight2 (c d V : Box) := c*c*c*c*c+V*(d*d*d*d*d)
def testD (a b D : Box) := (a+b*D).green && (a+fixed 3 2*b*D).green

def checkDown (t A X R D V : Box) (h v : ℕ) :=
  let d := valueAt h
  let w := valueAt v
  let q := num 1+d
  let C := (num 1-num 2*t)*q*q*q*frac 3 40*A*A
  let Y := fixed 5 16+frac 4 5*A
  let B := V*((num 1-d)*R*A-C*Y) - C*w
  R.green && (num 2*d*A*A-X).green && (w*w*V-A).green && testD B V D

def checkUp (t A X R D V : Box) (r u : ℕ) :=
  let c := valueAt r
  let d := valueAt u
  let S := num 2*t-num 1
  let G := S*fixed 3 16*weight1 c d-R
  let B := num 2*R*A - S*frac 9 80*weight2 c d V + G*A
  testD B (num 1) D && (G.green || testD (num 2*A*B + G*X) (num 2*A) D)

def approve (t A X R D V : Box) (p : Hint) :=
  A.green && V.green && match p with
    | .down h v => checkDown t A X R D V h v
    | .up r u => checkUp t A X R D V r u

def gate (u x t r m V : Box) (L H Z : CB) (p : Hint) :=
  let A := Z.a.v
  let U := Z.a.w
  let G := Z.b.v
  let E := G+x*(Z.b.w+r*G)
  let R := u*t*m*G - fixed 1 2*(U+u*t*m*E)
  let T := -m*A - fixed 1 2*(E-x*m*U)
  L.a.v.green && H.a.v.green && approve t A (u*x*t*G*G) R (u*t*G*T) V p

def inspect (a b e : Box) (p : Hint) :=
  let q := baseJet a b e
  let V := a*fixed 1 16 + num 3*q.2.2.1 + fixed 5 2*e*(num 1-e)
  screen a b e && gate a b e q.1 (q.2.1*fixed 1 8) V q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 p

noncomputable section

def region (t : ℝ) : Hint → Prop
  | .down _ _ => 2*t ≤ 1
  | .up _ _ => 1 ≤ 2*t

def val (n : ℕ) : ℝ := n/1024
def lowC (t A h : ℝ) := (1-2*t)*(1+h)*(1+h)*(1+h)*(3/40)*A*A
def lowY (A : ℝ) := 5/16+(4/5)*A
def lowB (t A R V h v : ℝ) := V*((1-h)*R*A-lowC t A h*lowY A)-lowC t A h*v
def upG (t R r u : ℝ) := (2*t-1)*(3/16)*(r*r*r+u*u*u)-R
def upB (t A R V r u : ℝ) :=
  2*R*A-(2*t-1)*(9/80)*(r*r*r*r*r+V*(u*u*u*u*u))+upG t R r u*A

theorem down_ok {t A X R D V h v : ℝ} (hV : 0 < V) (he : X ≤ 2*h*A*A)
    (hv : A ≤ v*v*V) (hp : 0 ≤ lowB t A R V h v + V*lower D) :
    Lower t A X R D V (5/8) v h := by
  refine ⟨by rw [sq,←mul_assoc];exact he,by rw [sq];exact hv,?_⟩
  apply le_of_mul_le_mul_left _ hV
  unfold lowB lowC lowY at hp
  rw [←mul_assoc V, mul_assoc V _ ((5/8+A/(5/8))/2+v/V)]
  field_simp
  linarith

theorem up_ok {t A X R D V r u : ℝ} (hp : 0 ≤ upB t A R V r u + 1*lower D)
    (hq : 0 ≤ upG t R r u ∨
      0 ≤ 2*A*upB t A R V r u + upG t R r u*X+2*A*lower D) :
    Cert.Upper t A X R D V r u := by
  have h : upG t R r u = Tangent t R r u := by unfold upG Tangent;ring
  have e : upB t A R V r u + 1*lower D =
      2*R*A + lower D - charge t V r u + Tangent t R r u*A := by
    unfold upB charge
    rw [h];ring
  refine ⟨by rwa [←e],?_⟩
  rw [←e,←h]
  exact hq.imp_right (fun hh => by linarith)

end
end Lag.Pack
