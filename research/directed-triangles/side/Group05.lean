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

-- Successor lists 34,34,-,2,2
def diagram40 : Diagram :=
  (five (five false false false true true) (five false false false true true) (five false false false false false) (five false false true false false) (five false false true false false))
theorem reject40 (b : Problem r x y p q a diagram40) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 36 (b.joint (five true false false false false)))
       (b.mul 220 (b.partialCost (five true true false false false))))
       (b.mul 45 (b.joint (five true true true true false))))
       (b.mul 9 (b.joint (five true true false false true))))
       (b.mul 36 (b.joint (five false true true false true))))
       (b.mul 120 (b.positive (b.level 0))))
       (b.mul 120 (b.positive (b.level 1))))
       (b.mul 420 (b.positive (b.level 2))))
       (b.mul 60 (b.positive (b.level 3))))
       (b.mul 60 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,34,-,24,2
def diagram41 : Diagram :=
  (five (five false false false true true) (five false false false true true) (five false false false false false) (five false false true false true) (five false false true false false))
theorem reject41 (b : Problem r x y p q a diagram41) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6 (b.joint (five false true false false false)))
       (b.mul 40 (b.partialCost (five true true false false false))))
       (b.mul 6 (b.joint (five true false false false true))))
       (b.mul 9 (b.joint (five true true true false true))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,3,4,2,1
def diagram42 : Diagram :=
  (five (five false false false true true) (five false false false true false) (five false false false false true) (five false false true false false) (five false true false false false))
theorem reject42 (b : Problem r x y p q a diagram42) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 60 (b.partialCost (five true false false false false)))
       (b.mul 7 (b.joint (five false false true true false))))
       (b.mul 7 (b.joint (five false true false false true))))
       (b.mul 13 (b.joint (five false true true true true))))
       (b.mul 45 (b.positive (b.level 1))))
       (b.mul 45 (b.positive (b.level 2))))
       (b.mul 45 (b.positive (b.level 3))))
       (b.mul 45 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,3,-,2,12
def diagram43 : Diagram :=
  (five (five false false false true true) (five false false false true false) (five false false false false false) (five false false true false false) (five false true true false false))
theorem reject43 (b : Problem r x y p q a diagram43) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 26 (b.partialCost (five true true false false false)))
       (b.mul 18 (b.joint (five false false true false false))))
       (b.mul 14 (b.sink 2)))
       (b.mul 45 (b.joint (five true true false true false))))
       (b.mul 80 (b.partialCost (five true true false false true))))
       (b.mul 60 (b.positive (b.level 0))))
       (b.mul 60 (b.positive (b.level 1))))
       (b.mul 240 (b.positive (b.level 2))))
       (b.mul 60 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 34,3,-,2,123
def diagram44 : Diagram :=
  (five (five false false false true true) (five false false false true false) (five false false false false false) (five false false true false false) (five false true true true false))
theorem reject44 (b : Problem r x y p q a diagram44) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 40 (b.partialCost (five true true false false false)))
       (b.mul 6 (b.joint (five true false true false false))))
       (b.mul 6 (b.joint (five false true true false false))))
       (b.mul 9 (b.joint (five true true true false false))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 34,24,4,-,3
def diagram45 : Diagram :=
  (five (five false false false true true) (five false false true false true) (five false false false false true) (five false false false false false) (five false false false true false))
theorem reject45 (b : Problem r x y p q a diagram45) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 285 (b.partialCost (five false true false false false)))
       (b.mul 375 (b.partialCost (five true true false false false))))
       (b.mul 450 (b.joint (five false false true false false))))
       (b.mul 142 (b.partialCost (five false true true false false))))
       (b.mul 818 (b.sink 3)))
       (b.mul 345 (b.joint (five false true true false true))))
       (b.mul 96 (b.joint (five false false false true true))))
       (b.mul 460 (b.positive (b.level 1))))
       (b.mul 1060 (b.positive (b.level 2))))
       (b.mul 3040 (b.positive (b.level 3))))
       (b.mul 760 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,24,3,-,2
def diagram46 : Diagram :=
  (five (five false false false true true) (five false false true false true) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject46 (b : Problem r x y p q a diagram46) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1320 (b.partialCost (five false true false false false)))
       (b.mul 161 (b.joint (five false false true false false))))
       (b.mul 31 (b.joint (five false true false true false))))
       (b.mul 611 (b.joint (five false false false false true))))
       (b.mul 1920 (b.partialCost (five false true false false true))))
       (b.mul 320 (b.joint (five false false true true true))))
       (b.mul 659 (b.joint (five false true true true true))))
       (b.mul 920 (b.positive (b.level 1))))
       (b.mul 1520 (b.positive (b.level 2))))
       (b.mul 6080 (b.positive (b.level 3))))
       (b.mul 2120 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,4,12
def diagram47 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false false false false true) (five false true true false false))
theorem reject47 (b : Problem r x y p q a diagram47) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 196020 (b.partialCost (five true true false false false)))
       (b.mul 34840 (b.sink 2)))
       (b.mul 20385 (b.joint (five true false true false false))))
       (b.mul 154035 (b.joint (five false false false true false))))
       (b.mul 118250 (b.partialCost (five true false false true false))))
       (b.mul 13545 (b.joint (five true true false true false))))
       (b.mul 123000 (b.partialCost (five true true false true false))))
       (b.mul 82080 (b.joint (five true false true true true))))
       (b.mul 10836 (b.positive b.gap)))
       (b.mul 136620 (b.positive (b.level 0))))
       (b.mul 957060 (b.positive (b.level 2))))
       (b.mul 314820 (b.positive (b.level 3))))
       (b.mul 198630 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
