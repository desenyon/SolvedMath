module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace Spectral

def c : ℝ := 11/10
def b (z : ℝ) := (1-z)/3
def h (t z : ℝ) := t + c * (1-3*t+2*z)/6
def P (b a : ℝ) := c*b+(2-c)*a+c*a^2
def D (b x v : ℝ) := x * P b x + (2-c+2*c*x)*v
def N (b x v : ℝ) :=
  c*x*(b-x+x^2)*(1+x)+(2*(1-x)-c*(1+x)*(1-2*x))*v
def gap (m x v t z A Q : ℝ) :=
  2*h t z*(N (b z) x v+A*(1-x)*D (b z) x v)-
    Q*(1-x)*D (b z) x v*(2*h t z-m*P (b z) m-D (b z) x v)
def alpha (m : ℝ) := 11/60*(1-2*m)
def delta (m : ℝ) := 403/500 + 75/100*(1/3-m)
def g0 (m x : ℝ) := gap m x 0 m (m^2) (alpha m) (delta m)
def low (m : ℝ) := m*(1-2*m)
def g1 (m x : ℝ) :=
  let t := (1-m)^2-2*low m
  gap m x 0 (m^2+t) (m^3+m*t) (alpha m) (403/500)
def g2 (m x u : ℝ) :=
  let l := low m+u*(x*(1-m-x)-low m)
  let t := (1-m)^2-2*l
  gap m x (x*(1-m-x)-l) (m^2+t) (m^3+m*t) (alpha m) (403/500)
def g3 (m x u : ℝ) :=
  let l := u*(x*(1-m-x))
  let t := (1-m)^2-2*l
  gap m x (x*(1-m-x)-l) (m^2+t) (m^3+(1-m)*t) 0 (403/500)
end Spectral
