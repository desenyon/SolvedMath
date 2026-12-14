import Std
/-! Exact local certificates for the four-edge star.
All tests use integer numerators. The reduction is by the Lean kernel.
A minus sign is counted as one. -/
namespace Four
def rg (d : Nat) := List.range (d+1)
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- Numerator of the Walsh coefficient indexed by k of r signs. -/
def wal (r k : Nat) (f : Nat → Int) : Int :=
  ((rg k).map fun i => ((rg (r-k)).map fun j =>
    (-1:Int)^i * choose k i * choose (r-k) j * f (i+j)).sum).sum

def ok (d i : Nat) : Int := if i ≤ 3 ∧ d ≤ i+3 then 1 else 0
def before (d r u j : Nat) : Int := 4 * ok d (u+j) * ok d (u+(r-j))
def after (d r u j : Nat) : Int :=
  before d r u j + if d = 4 ∧ r = 4 then (-1:Int)^j else 0

def lift (d : Nat) : Bool := (rg d).all fun r =>
  (rg (d-r)).all fun u => (rg r).all fun k =>
    let a := wal r k (before d r u)
    let b := wal r k (after d r u)
    if k%2 = 1 then decide (a = 0 ∧ b = 0)
    else decide (a.natAbs ≤ (-1:Int)^(k/2) * b)

/-- Single local coefficient with denominator 8. -/
def one (d k : Nat) : Int := (8 * wal d k (ok d)) / (2^d : Int)

def base (d : Nat) : Nat := if d = 5 then 25 else if d = 4 then 50 else 64
def joint (d k l : Nat) : Nat :=
  if k%2 ≠ l%2 then 0
  else if k%2 = 1 then (if d = 4 then 1 else 0)
  else if k+l = 0 then base d
  else if k = 0 ∨ l = 0 then base d / 5
  else base d / 25

/-- k,l are the two sizes and j is their intersection size. -/
def compareLocal (d : Nat) : Bool := (rg d).all fun k =>
  (rg d).all fun l => (rg (min k l)).all fun j =>
    let x := one d k * one d l +
      (if d = 4 ∧ k+l = 4 ∧ j = 0 then (-1:Int)^l else 0)
    decide (x.natAbs ≤ joint d k l)

def divisible (d : Nat) : Bool := (rg d).all fun k =>
  decide (one d k * (2^d : Int) = 8 * wal d k (ok d))

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem first : (rg 5).all lift = true := by decide +kernel
theorem exactCoeff : (rg 5).all divisible = true := by decide +kernel
theorem second : (rg 5).all compareLocal = true := by decide +kernel

/-- U,V are products of (1+x),(1-x) respectively. Each neighbor has
ten equiprobable labels, eight of which contribute zero spin. -/
def mom (bias : Bool) : Nat → Nat → Nat → Nat
  | 0, u, v =>
    let z := (16+2*u+2*v)^5
    if bias then 8*z + (16+3*u+v)^5 + (16+u+3*v)^5 else 10*z
  | n+1, u, v => 8 * mom bias n u v + mom bias n (2*u) 0 + mom bias n 0 (2*v)
def num (d : Nat) := (2^d * base d)^5 * mom (d == 4) d 1 1
def den (d : Nat) := 64^5 * 10^(d+1) * 20^5

theorem strict : (rg 4).all (fun d => decide (num d < 384080 * den d)) = true := by
  decide +kernel
theorem sharp : num 5 = 384080 * den 5 := by decide +kernel
end Four
