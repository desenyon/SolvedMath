module
public import P.Compression
public import P.Finite

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}

def firstWall (A : Parameters) (c : ℝ) := exp (101+A.a*(A.C+log A.R-c+1))
def stopWall (A : Parameters) (δ : ℝ) := exp (1+A.a*(A.C-6-log (200*δ)))
def finalWall (P Q : Parameters) :=
  exp (101+Q.a*(Q.C-P.C^6/(2*P.C)+log (Q.R*P.C^6*P.C)))

structure Design where
  A : Parameters
  κ : ℝ
  T : ℝ
  U : ℝ
  S : ℕ
  δ : ℝ
  b : ℝ
  B : ℝ
  η : ℝ
  base : ℝ

namespace Design

structure Ok (d : Design) (c ε : ℝ) : Prop where
  kp : 0 ≤ d.κ
  tp : 0 ≤ d.T
  u : d.U = exp (d.T+5-c)
  dp : 0 < d.δ
  ds : d.δ ≤ 1/1000
  bp : 1 ≤ d.b
  scale : 1 ≤ d.B
  single : 1 ≤ d.B*d.δ^2
  ep : 0 < d.η
  basep : 0 < d.base
  cut : d.κ*firstWall d.A c + d.base < ε
  stop : 1 ≤ d.κ*stopWall d.A d.δ
  cushion : 100*d.δ*d.U ≤ d.S
  depth : (d.S:ℝ)+1 ≤ 200*d.δ*d.U
  height : floorB d.b+2 ≤ d.δ*d.U
  root : 100/√(d.S:ℝ) ≤ d.δ

def front (d : Design) (p : ℕ → ℝ) (n : ℕ) : Front :=
  ⟨frame d.A (capN d.U n) (pace p n),p n,n,d.κ,amplification d.U,d.U,d.S,
    (n:ℝ)-d.T/pace p n,d.base⟩

def middle (d : Design) (P : Parameters) (p : ℕ → ℝ) (n : ℕ) : Regime :=
  ⟨frame P (capN d.U n) (pace p n),p n,1+8*d.δ,d.b,d.B,d.η⟩

def late (d : Design) (P : Parameters) (p : ℕ → ℝ) (n : ℕ) : Stage :=
  let D := frame P (capN d.U n) (pace p n)
  ⟨D,p n,1+6*d.δ,d.b,d.δ,1/(d.δ*volume D),P.R*volume D,d.η/2⟩

def terminal (d : Design) (P Q : Parameters) (p : ℕ → ℝ) (n : ℕ) :=
  frame Q (endN d.U (P.C^6) n) (endRate p d.U (P.C^6) n)

def entryCost (d : Design) (P : Parameters) (c : ℝ) :=
  amplification d.U*(exp (-(d.δ*d.b))+(8*provisions d.b d.B+2*exp (2-c))/P.C +
    d.η+4*10^16/P.R)

def lateCost (d : Design) (P : Parameters) :=
  d.η/2+(plateauFee d.b+1000)/P.C+exp (-(P.C-41)/100)*(P.C^6)^4*P.R/d.δ

def endCost (P Q : Parameters) (c : ℝ) :=
  finalWall P Q + (tollScale*(2/Q.C)+exp (2-(c-1+log (P.C^6)))) +
    2*10^16*(P.C^6)^3*P.C^5/Q.R

structure Valid (d : Design) (P Q : Parameters) (c : ℝ) : Prop where
  big : 100 ≤ P.C*d.δ
  size : P.R ≤ P.C
  entry : d.entryCost P c < d.base
  stage : d.lateCost P < d.η
  last : endCost P Q c < d.η/2

