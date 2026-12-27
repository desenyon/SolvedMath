module
public import L.Signal
@[expose] public section
namespace Lag.Pack

def pilot (top : Bool) (L H A G R D : Box) :=
  if top then
    H.green && (R-frac 25 1000).green && (frac 26 1000-R).green && (D+frac 4 10000).green
  else
    L.green && (frac 12 1000-A).green && (frac 1 25-G).green && (frac 1 25+G).green &&
      (R-frac 48 1000).green && (D+frac 1 1000000).green

def edgeGate (top : Bool) (u x t r m : Box) (L H Z : CB) :=
  let A := Z.a.v
  let U := Z.a.w
  let G := Z.b.v
  let E := G+x*(Z.b.w+r*G)
  let R := u*t*m*G - fixed 1 2*(U+u*t*m*E)
  let T := -m*A - fixed 1 2*(E-x*m*U)
  pilot top L.a.v H.a.v A G R (t*G*T)

def boundary (top : Bool) (u x t : Box) :=
  let q := baseJet u x t
  screen u x t && edgeGate top u x t q.1 (q.2.1*fixed 1 8) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

def steps (top : Bool) (u x t : Box) :=
  rising top ⟨u,num 1⟩ (.fix x) (.fix t) &&
  rising top (.fix u) ⟨x,-num 1⟩ (.fix t) &&
  rising top (.fix u) (.fix x) ⟨t,if top then -fixed 1 8 else fixed 1 8⟩

def edgeU : Pane := ⟨0,154618822656⟩
def edgeX : Pane := ⟨21526376087552,21704617230336⟩
def edgeT (top : Bool) : Pane :=
  if top then ⟨2190433320960,2199023255552⟩ else ⟨0,8589934592⟩

def ramps (top : Bool) :=
  let a := edgeU.enc 1
  let b := edgeX.enc 22
  let e := (edgeT top).enc 28
  boundary top a b e && steps top a b e
end Lag.Pack
