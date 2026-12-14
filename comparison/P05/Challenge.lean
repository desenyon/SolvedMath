/- Statement targets for paper 05. Only the challenge contains proof holes.
   See SolvedMath/Weighted.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Weighted

def words : List Nat :=
  (List.range 128).filter fun x => (x &&& (x >>> 1)) == 0

def bit (x j : Nat) : Nat := (x >>> (6 - j)) % 2

def gap (u v x j : Nat) : Nat := 2 + u * bit x j + v * bit x (j+3)

def bitsAfter (u v x : Nat) : List Nat :=
  (List.range 4).flatMap fun j =>
    List.replicate (gap u v x j - 1) 0 ++ [1]

def edges (u v x : Nat) : List (Nat × Int) :=
  let bits := bitsAfter u v x
  (List.range (gap u v x 0)).map fun s =>
    let y := (bits.drop s).take 7
    (y.foldl (fun a b => 2*a+b) 0, Int.ofNat (v * (y.take 3).sum) - Int.ofNat s)

def potential (u x : Nat) : Int :=
  if u == 1 then
    if [17,18,20,33,34,80,81,82].contains x then 1 else 0
  else if x == 17 then 2
  else if [5,9,10,18,20,33,34,36].contains x then 1 else 0

def check (u v : Nat) : Bool :=
  words.all fun x =>
    decide (gap u v x 0 + 6 ≤ (bitsAfter u v x).length) &&
    (edges u v x).all fun e =>
      words.contains e.1 && (edges u v e.1).all fun f =>
        decide (f.2 - e.2 + potential u x - potential u f.1 ≤ 1)

def pairCount (u v : Nat) : Nat :=
  (words.map fun x => ((edges u v x).map fun e => (edges u v e.1).length).sum).sum

def layers (u v target : Nat) : Nat → List Nat
  | 0 => [target]
  | n+1 =>
    let old := layers u v target n
    words.filter fun x =>
      old.contains x || (edges u v x).any fun e => old.contains e.1

def sizes (u v target : Nat) : List Nat :=
  (List.range 5).map fun n => (layers u v target n).length

set_option maxRecDepth 20000

set_option maxHeartbeats 4000000

theorem wordCount : words.length = 34 := by sorry

theorem order12 : check 1 2 = true := by sorry

theorem order21 : check 2 1 = true := by sorry

theorem counts : pairCount 1 2 = 298 ∧ pairCount 2 1 = 313 := by sorry

theorem reach12 : layers 1 2 40 4 = words := by sorry

theorem reach21 : layers 2 1 72 4 = words := by sorry

theorem layerSizes : sizes 1 2 40 = [1,7,21,30,34] ∧
    sizes 2 1 72 = [1,5,18,28,34] := by sorry

inductive Reaches (u v : Nat) : Nat → Nat → Prop
  | refl (x) : Reaches u v x x
  | step {x y z a} : (y,a) ∈ edges u v x → Reaches u v y z → Reaches u v x z

theorem reaches_of_mem {u v target x n : Nat}
    (hx : x ∈ layers u v target n) : Reaches u v x target := by sorry

inductive Walk (u v : Nat) : Nat → Nat → Nat → Int → Prop
  | nil (x) : Walk u v x x 0 0
  | step {x y z finish n a b w} :
      (y,a) ∈ edges u v x → (z,b) ∈ edges u v y →
      Walk u v z finish n w →
      Walk u v x finish (n+1) (b-a+w)

theorem edgeInfo {u v x y : Nat} {a : Int} (hc : check u v = true)
    (hx : x ∈ words) (e : (y,a) ∈ edges u v x) :
    y ∈ words ∧ ∀ z b, (z,b) ∈ edges u v y →
       b - a + potential u x - potential u z ≤ 1 := by sorry

theorem walkBound {u v x z n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (path : Walk u v x z n w) :
    w + potential u x - potential u z ≤ (n : Int) := by sorry

def Sharp (u v : Nat) : Prop :=
  (∀ x n w, x ∈ words → 0 < n → Walk u v x x n w → w ≤ (n : Int)) ∧
  (∀ start, start ∈ words →
     ∃ x, x ∈ words ∧ Reaches u v start x ∧ Walk u v x x 1 1)

theorem sharp_of_checks {u v target : Nat}
    (hc : check u v = true) (ht : target ∈ words)
    (hr : layers u v target 4 = words) (hloop : Walk u v target target 1 1) :
    Sharp u v := by sorry

theorem loop12 : Walk 1 2 40 40 1 1 := by sorry

theorem loop21 : Walk 2 1 72 72 1 1 := by sorry

theorem maxMeanOne : Sharp 1 2 ∧ Sharp 2 1 := by sorry

theorem loopOffsets :
    (edges 1 2 40)[1]? = some (18,1) ∧ (edges 1 2 18)[0]? = some (40,2) ∧
    (edges 2 1 72)[2]? = some (21,-1) ∧ (edges 2 1 21)[1]? = some (72,0) := by sorry

theorem shiftPairing {u v x z n : Nat} {w : Int} (path : Walk u v x z n w)
    {start finish : Nat} {a b : Int} (left : (x,a) ∈ edges u v start)
    (right : (finish,b) ∈ edges u v z) :
    Walk u v start finish (n+1) (b-a-w) := by sorry

theorem rotateCycle {u v x n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (hn : 0 < n) (path : Walk u v x x n w) :
    ∃ y, y ∈ words ∧ Reaches u v x y ∧ Walk u v y y n (-w) := by sorry

theorem lowerBound {u v x n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (path : Walk u v x x n w) : -(n : Int) ≤ w := by sorry

end SolvedMath.Weighted
