/- Statement targets for paper 09. Only the challenge contains proof holes.
   See SolvedMath/Radius.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Radius

set_option maxHeartbeats 1200000

abbrev Vertex := Fin 270881

def depth (i : Nat) : Nat :=
  if i = 0 then 0 else if i < 33 then 1 else if i < 545 then 2
  else if i < 8737 then 3 else 4

def parent (i : Nat) : Nat :=
  if i < 33 then 0 else if i < 8737 then (i - 17) / 16
  else (i + 8703) / 32

def first (i : Nat) : Nat :=
  if i = 0 then 1 else if i < 545 then 16*i + 17 else 32*i - 8703

def branching (i : Nat) : Nat :=
  if i = 0 then 32 else if i < 545 then 16 else if i < 8737 then 32 else 0

def weight (i : Nat) : Nat :=
  if i = 0 then 512 else if i < 33 then 128 else if i < 545 then 32
  else if i < 8737 then 8 else 1

def mark (i : Nat) : Int :=
  if i = 0 then 0 else if i < 2 then -1 else if i < 33 then 1
  else if i < 49 then -2 else if i < 545 then 2 else if i < 801 then -3
  else if i < 8737 then 3 else if i < 16929 then -4 else 4

def Adj (u v : Vertex) : Prop :=
  (0 < u.val ∧ parent u.val = v.val) ∨ (0 < v.val ∧ parent v.val = u.val)

theorem symmetric (u v : Vertex) : Adj u v → Adj v u := by sorry

theorem parentLower (i : Nat) (h : 0 < i) : parent i < i := by sorry

theorem loopless (v : Vertex) : ¬ Adj v v := by sorry

theorem childIff (u : Vertex) (i : Nat) :
    (0 < i ∧ i < 270881 ∧ parent i = u.val) ↔
    (first u.val ≤ i ∧ i < first u.val + branching u.val) := by sorry

theorem depthParent (i : Nat) (hp : 0 < i) (hi : i < 270881) :
    depth (parent i) + 1 = depth i := by sorry

theorem markParent (i : Nat) (hp : 0 < i) (hi : i < 270881) :
    mark (parent i) ≤ mark i + 1 ∧ mark i ≤ mark (parent i) + 1 := by sorry

inductive Walk : Vertex → Vertex → Nat → Prop where
  | stay (u : Vertex) : Walk u u 0
  | extend {u v w n} : Walk u v n → Adj v w → Walk u w (n+1)

theorem rootWalk (u : Vertex) : Walk 0 u (depth u.val) := by sorry

theorem walkVariation {u v : Vertex} {n : Nat} (h : Walk u v n) :
    mark u.val ≤ mark v.val + n ∧ mark v.val ≤ mark u.val + n := by sorry

def Covers (u : Vertex) (r : Nat) := ∀ v, ∃ n, n ≤ r ∧ Walk u v n

theorem radiusFour : Covers 0 4 ∧ ∀ u r, Covers u r → 4 ≤ r := by sorry

theorem neighbors (u v : Vertex) : Adj u v ↔
    (0 < u.val ∧ parent u.val = v.val) ∨
    (first u.val ≤ v.val ∧ v.val < first u.val + branching u.val) := by sorry

theorem indexedChild (u : Vertex) (j : Fin (branching u.val)) :
    u.val < first u.val + j.val ∧ first u.val + j.val < 270881 ∧
    parent (first u.val + j.val) = u.val := by sorry

def adjSum (i : Nat) (f : Nat → Nat) :=
  (if i = 0 then 0 else f (parent i)) +
  Fin.foldr (branching i) (fun j r => f (first i + j.val) + r) 0

theorem positiveEigenvector (u : Vertex) :
    0 < weight u.val ∧ adjSum u.val weight = 8 * weight u.val := by sorry

def degree (i : Nat) := branching i + if i = 0 then 0 else 1

theorem leafDegrees (u : Vertex) (hl : 8737 ≤ u.val) :
    degree u.val = 1 ∧ degree (parent u.val) = 33 := by sorry

theorem countsAndViolations :
    33-1 = 32 ∧ 545-33 = 32*16 ∧ 8737-545 = 32*16*16 ∧
    270881-8737 = 32*16*16*32 ∧ 270881-8737 = 8^6 ∧
    270881-1 > 8^6 ∧ (270881-8737)^2 > 33*(8^5)^2 := by sorry

def LayerBound (M N T R : Int) : Prop :=
  ∀ x y : Int, 0 < x → 0 < y →
    (2*x*y - x^2)*M*R + x^2*N ≤ T*R*y^2

theorem jointBound (M N T R : Int) (hM : 0 < M) (hT : 0 < T)
    (h : LayerBound M N T R) :
    4*T*N + R*(2*M-T)^2 ≤ R*T^2 := by sorry

theorem treeProduct (M N T R : Int) (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 < R)
    (h : LayerBound M N T R) :
    3*M*R+9*N ≤ 4*T*R ∧ 27*M*N ≤ 4*R*T^2 := by sorry

theorem optimizerIdentity (q d a b s : Int) :
    b*(((q+2)*b-a-2*s)*(d+1) - (q-d)*(b*d+a)) =
    (b*(d+1)-s)^2 + ((q+1)*b*(b-a)-s^2) := by sorry

theorem optimizer (q d a b s : Int) (hb : 0 < b) (hs : s^2 = (q+1)*b*(b-a)) :
    (q-d)*(b*d+a) ≤ ((q+2)*b-a-2*s)*(d+1) := by sorry

theorem exponentRanges (r : Nat) (hr : 1 ≤ r) :
    (r+2 < 2*r ↔ 3 ≤ r) ∧ (r+1 < 2*r-1 ↔ 3 ≤ r) ∧
    (r+1 < 2*r ↔ 2 ≤ r) := by sorry

end SolvedMath.Radius
