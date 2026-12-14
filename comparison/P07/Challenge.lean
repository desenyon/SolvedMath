/- Statement targets for paper 07. Only the challenge contains proof holes.
   See SolvedMath/Dilation.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Dilation

def delta (r : Nat) (bit : Bool) : Nat :=
  if r = 0 then 1 else if r = 1 ∧ bit = true then 1 else 2

def B (q : Nat) (z : Nat → Bool) (n : Nat) : Nat :=
  (q+1)*(n/q) + n%q + delta (n%q) (z (n/q))

def attained (q : Nat) (z : Nat → Bool) (t v : Nat) : Prop :=
  ∃ n, t * B q z n = B q z (t*n) + v

variable {q t r j s : Nat} {z : Nat → Bool}

theorem block (m : Nat) (hr : r < q) :
    B q z (q*m+r) = (q+1)*m + r + delta r (z m) := by sorry

theorem balance (m : Nat) (hr : r < q) (hs : s < q) (h : t*r = q*j+s) :
    t * B q z (q*m+r) + j + delta s (z (t*m+j)) =
    B q z (t*(q*m+r)) + t*delta r (z m) := by sorry

theorem small_bounds (hq : 3 ≤ q) (ht : 2 ≤ t) (htq : t ≤ q) (n : Nat) :
    B q z (t*n) + t ≤ t*B q z n + 2 ∧ t*B q z n + 2 ≤ B q z (t*n)+2*t := by sorry

theorem range_one (v : Nat) : attained q z 1 v ↔ v = 0 := by sorry

theorem small_range (hq : 3 ≤ q) (ht : 2 ≤ t) (htq : t ≤ q)
    (hz0 : z 0 = false) (hz1 : z 1 = true) (v : Nat) :
    attained q z t v ↔ t-2 ≤ v ∧ v ≤ 2*t-2 := by sorry

theorem large_missing (hq : 3 ≤ q) (ht : q+2 ≤ t) :
    ¬ attained q z t (t-2) := by sorry

theorem large_gap (hq : 3 ≤ q) (ht : q+2 ≤ t) (hz : z 1 = true) :
    (∃ v, attained q z t v ∧ v < t-2) ∧
    ¬ attained q z t (t-2) ∧ attained q z t (t-1) := by sorry

def pairValue (q : Nat) (u v : Bool) : Nat :=
  if u then (if v then q-1 else q-2)
  else (if v then 2*q else 2*q-1)

theorem border_row (hq : 3 ≤ q) (m : Nat) :
    (q+1)*B q z (q*m+1) = B q z ((q+1)*(q*m+1)) +
      pairValue q (z m) (z ((q+1)*m+1)) := by sorry

theorem border_support (hq : 3 ≤ q) (v : Nat) :
    attained q z (q+1) v ↔
      (q ≤ v ∧ v ≤ 2*q-2) ∨ ∃ m, v = pairValue q (z m) (z ((q+1)*m+1)) := by sorry

theorem border_full (hq : 3 ≤ q)
    (pairs : ∀ u v, ∃ m, z m = u ∧ z ((q+1)*m+1) = v) (v : Nat) :
    attained q z (q+1) v ↔ q-2 ≤ v ∧ v ≤ 2*q := by sorry

theorem border_missing (hq : 3 ≤ q)
    (noPair : ∀ m, z m = false → z ((q+1)*m+1) ≠ false) :
    ¬ attained q z (q+1) (2*q-1) := by sorry

def ZeroRule (q h : Nat) (z : Nat → Bool) : Prop :=
  ∀ m, z m = false → (h*m)%q = 0 ∨ (h*m)%q = 1 ∨ (h*m)%q = q-1

theorem border_obstruction {h : Nat} (hq : 3 ≤ q) (hh : 2*h < q)
    (bad : 3 ≤ h ∨ (h = 2 ∧ q%2 = 0)) (hz : ZeroRule q h z) :
    ¬ attained q z (q+1) (2*q-1) := by sorry

structure Bits (q h : Nat) (z : Nat → Bool) : Prop where
  zero : ∀ m i, h*m = q*i → z m = false
  first : ∀ m i, h*m = q*i + 1 → z m = !(z i)
  last : ∀ m i, h*m + 1 = q*(i+1) → z m = !(z (m-i-1))
  middle : ∀ m i r, h*m = q*i+r → 2 ≤ r → r+2 ≤ q → z m = true

theorem pairs_one (hq : 3 ≤ q) (R : Bits q 1 z) :
    ∀ x y, ∃ m, z m = x ∧ z ((q+1)*m+1) = y := by sorry

theorem pairs_two (hq : 5 ≤ q) (ho : q%2 = 1) (R : Bits q 2 z) :
    ∀ x y, ∃ m, z m = x ∧ z ((q+1)*m+1) = y := by sorry

theorem initial {h : Nat} (hp : 1 ≤ h) (hh : 2*h < q)
    (R : Bits q h z) : z 0 = false ∧ z 1 = true := by sorry

def Interval (q : Nat) (z : Nat → Bool) (t : Nat) : Prop :=
  ∀ a b v, attained q z t a → attained q z t b → a < v → v < b → attained q z t v

theorem border_range {h : Nat} (hq : 3 ≤ q) (hh : 2*h < q)
    (R : Bits q h z) (ok : h = 1 ∨ (h = 2 ∧ q%2 = 1)) (v : Nat) :
    attained q z (q+1) v ↔ q-2 ≤ v ∧ v ≤ 2*q := by sorry

theorem interval_criterion {h : Nat} (hq : 3 ≤ q) (hp : 1 ≤ h) (hh : 2*h < q)
    (R : Bits q h z) (ht : 1 ≤ t) :
    Interval q z t ↔ t ≤ q ∨ (t = q+1 ∧ (h = 1 ∨ (h = 2 ∧ q%2 = 1))) := by sorry

end SolvedMath.Dilation
