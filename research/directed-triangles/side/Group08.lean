import Branch

/-! Generated from the integer coefficients in merge.json.
Each row is a theorem about the actual graph. Check all columns
of each combined inequality by kernel reduction. -/
namespace Triangle.Strict.Five
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Successor lists 3,2,3,-,012
def diagram64 : Diagram :=
  (five (five false false false true false) (five false false true false false) (five false false false true false) (five false false false false false) (five true true true false false))
theorem reject64 (b : Problem r x y p q a diagram64) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 3528 (b.joint (five false false true false false)))
       (b.mul 42921 (b.joint (five true true true false false))))
       (b.mul 135819 (b.joint (five false true false true false))))
       (b.mul 204480 (b.partialCost (five true false false false true))))
       (b.mul 115400 (b.partialCost (five false true false false true))))
       (b.mul 29169 (b.joint (five true true false false true))))
       (b.mul 176200 (b.partialCost (five true true false false true))))
       (b.mul 64611 (b.joint (five false true true true true))))
       (b.mul 96120 (b.positive (b.level 0))))
       (b.mul 363360 (b.positive (b.level 1))))
       (b.mul 148080 (b.positive (b.level 2))))
       (b.mul 880680 (b.positive (b.level 3))))
       (b.mul 125040 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,234,4,-,0
def diagram65 : Diagram :=
  (five (five false false false true false) (five false false true true true) (five false false false false true) (five false false false false false) (five true false false false false))
theorem reject65 (b : Problem r x y p q a diagram65) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 240 (b.joint (five false false true true false)))
       (b.mul 396 (b.joint (five true false true true false))))
       (b.mul 816 (b.joint (five false false false true true))))
       (b.mul 1194 (b.joint (five true false true true true))))
       (b.mul 30 (b.joint (five false true true true true))))
       (b.mul 175 (b.joint (five true true true true true))))
       (b.mul 140 (b.positive b.gap)))
       (b.mul 2120 (b.positive (b.level 0))))
       (b.mul 40 (b.positive (b.level 1))))
       (b.mul 2480 (b.positive (b.level 2))))
       (b.mul 3620 (b.positive (b.level 3))))
       (b.mul 2720 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,234,-,2,0
def diagram66 : Diagram :=
  (five (five false false false true false) (five false false true true true) (five false false false false false) (five false false true false false) (five true false false false false))
theorem reject66 (b : Problem r x y p q a diagram66) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 110 (b.joint (five false false true false false)))
       (b.mul 754 (b.joint (five true false true false false))))
       (b.mul 405 (b.joint (five false false false false true))))
       (b.mul 60 (b.partialCost (five true true false false true))))
       (b.mul 205 (b.joint (five true true true false true))))
       (b.mul 79 (b.joint (five false false false true true))))
       (b.mul 1406 (b.joint (five true false true true true))))
       (b.mul 155 (b.joint (five true true true true true))))
       (b.mul 288 (b.positive b.gap)))
       (b.mul 2880 (b.positive (b.level 0))))
       (b.mul 4680 (b.positive (b.level 2))))
       (b.mul 1980 (b.positive (b.level 3))))
       (b.mul 2520 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,234,-,2,03
def diagram67 : Diagram :=
  (five (five false false false true false) (five false false true true true) (five false false false false false) (five false false true false false) (five true false false true false))
theorem reject67 (b : Problem r x y p q a diagram67) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 960 (b.sink 2))
       (b.mul 450 (b.joint (five true false true false false))))
       (b.mul 96 (b.joint (five false false false true false))))
       (b.mul 660 (b.partialCost (five false true false false true))))
       (b.mul 345 (b.joint (five true false false true true))))
       (b.mul 1060 (b.positive (b.level 0))))
       (b.mul 3040 (b.positive (b.level 2))))
       (b.mul 760 (b.positive (b.level 3))))
       (b.mul 460 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,234,4,2,0
def diagram68 : Diagram :=
  (five (five false false false true false) (five false false true true true) (five false false false false true) (five false false true false false) (five true false false false false))
theorem reject68 (b : Problem r x y p q a diagram68) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 15 (b.partialCost (five false true false false false)))
       (b.mul 3 (b.joint (five true false true true false))))
       (b.mul 3 (b.joint (five true false true false true))))
       (b.mul 3 (b.joint (five false false false true true))))
       (b.mul 9 (b.joint (five true false true true true))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,23,-,2,013
def diagram69 : Diagram :=
  (five (five false false false true false) (five false false true true false) (five false false false false false) (five false false true false false) (five true true false true false))
theorem reject69 (b : Problem r x y p q a diagram69) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 920 (b.sink 2))
       (b.mul 1350 (b.joint (five true false true false false))))
       (b.mul 288 (b.joint (five false false false true false))))
       (b.mul 1980 (b.partialCost (five false true false false true))))
       (b.mul 1960 (b.partialCost (five true true false false true))))
       (b.mul 948 (b.joint (five true false true false true))))
       (b.mul 87 (b.joint (five true false true true true))))
       (b.mul 3180 (b.positive (b.level 0))))
       (b.mul 9120 (b.positive (b.level 2))))
       (b.mul 2280 (b.positive (b.level 3))))
       (b.mul 1380 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,2,4,1,03
def diagram70 : Diagram :=
  (five (five false false false true false) (five false false true false false) (five false false false false true) (five false true false false false) (five true false false true false))
theorem reject70 (b : Problem r x y p q a diagram70) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 394 (b.joint (five true true true false false)))
       (b.mul 225 (b.joint (five true false false true false))))
       (b.mul 785 (b.joint (five false true true true false))))
       (b.mul 600 (b.partialCost (five true false false false true))))
       (b.mul 79 (b.joint (five false true false false true))))
       (b.mul 731 (b.joint (five true false true false true))))
       (b.mul 1800 (b.positive (b.level 0))))
       (b.mul 2880 (b.positive (b.level 1))))
       (b.mul 2880 (b.positive (b.level 2))))
       (b.mul 2880 (b.positive (b.level 3))))
       (b.mul 1080 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 3,24,-,1,02
def diagram71 : Diagram :=
  (five (five false false false true false) (five false false true false true) (five false false false false false) (five false true false false false) (five true false true false false))
theorem reject71 (b : Problem r x y p q a diagram71) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2130 (b.joint (five false false true false false)))
       (b.mul 4860 (b.joint (five true false false true false))))
       (b.mul 590 (b.joint (five true true false true false))))
       (b.mul 1395 (b.joint (five false false true true false))))
       (b.mul 4735 (b.joint (five true true true true false))))
       (b.mul 720 (b.partialCost (five true false false true true))))
       (b.mul 1845 (b.joint (five false false true true true))))
       (b.mul 3090 (b.joint (five true true true true true))))
       (b.mul 2472 (b.positive b.gap)))
       (b.mul 13580 (b.positive (b.level 0))))
       (b.mul 7100 (b.positive (b.level 1))))
       (b.mul 32120 (b.positive (b.level 2))))
       (b.mul 17900 (b.positive (b.level 3))))
       (b.mul 2460 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
