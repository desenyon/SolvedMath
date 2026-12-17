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

-- Successor lists 4,4,-,124,2
def diagram24 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false false false) (five false true true false true) (five false false true false false))
theorem reject24 (b : Problem r x y p q a diagram24) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6 (b.joint (five true false false false false)))
       (b.mul 40 (b.partialCost (five true true false false false))))
       (b.mul 9 (b.joint (five true true true false false))))
       (b.mul 6 (b.joint (five false true false false true))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,23,3,4,-
def diagram25 : Diagram :=
  (five (five false false false false true) (five false false true true false) (five false false false true false) (five false false false false true) (five false false false false false))
theorem reject25 (b : Problem r x y p q a diagram25) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 660 (b.partialCost (five true true false false false)))
       (b.mul 316 (b.joint (five false true true false false))))
       (b.mul 855 (b.partialCost (five true true true false false))))
       (b.mul 96 (b.joint (five false false false true false))))
       (b.mul 105 (b.sink 4)))
       (b.mul 450 (b.joint (five false false true false true))))
       (b.mul 29 (b.joint (five false true true true true))))
       (b.mul 460 (b.positive (b.level 1))))
       (b.mul 1060 (b.positive (b.level 2))))
       (b.mul 760 (b.positive (b.level 3))))
       (b.mul 3040 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,23,3,-,2
def diagram26 : Diagram :=
  (five (five false false false false true) (five false false true true false) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject26 (b : Problem r x y p q a diagram26) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 30 (b.joint (five false false false true false)))
       (b.mul 20 (b.partialCost (five true true false false true))))
       (b.mul 75 (b.joint (five false false true false true))))
       (b.mul 120 (b.joint (five true true true false true))))
       (b.mul 15 (b.joint (five false false false true true))))
       (b.mul 210 (b.joint (five true false false true true))))
       (b.mul 96 (b.positive b.gap)))
       (b.mul 280 (b.positive (b.level 0))))
       (b.mul 100 (b.positive (b.level 2))))
       (b.mul 1000 (b.positive (b.level 3))))
       (b.mul 400 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,234,3,-,2
def diagram27 : Diagram :=
  (five (five false false false false true) (five false false true true true) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject27 (b : Problem r x y p q a diagram27) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 405 (b.joint (five true false true true false)))
       (b.mul 30 (b.partialCost (five true true false false true))))
       (b.mul 170 (b.joint (five true true true false true))))
       (b.mul 540 (b.joint (five false false false true true))))
       (b.mul 295 (b.joint (five true false false true true))))
       (b.mul 10 (b.joint (five true true false true true))))
       (b.mul 515 (b.joint (five true false true true true))))
       (b.mul 144 (b.positive b.gap)))
       (b.mul 1620 (b.positive (b.level 0))))
       (b.mul 1350 (b.positive (b.level 2))))
       (b.mul 2700 (b.positive (b.level 3))))
       (b.mul 1800 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,23,3,-,1
def diagram28 : Diagram :=
  (five (five false false false false true) (five false false true true false) (five false false false true false) (five false false false false false) (five false true false false false))
theorem reject28 (b : Problem r x y p q a diagram28) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1668 (b.joint (five true true true true false)))
       (b.mul 11603 (b.joint (five true false false false true))))
       (b.mul 2400 (b.partialCost (five true false true false true))))
       (b.mul 10185 (b.joint (five true true true false true))))
       (b.mul 12468 (b.joint (five false false false true true))))
       (b.mul 2617 (b.joint (five true true false true true))))
       (b.mul 4597 (b.joint (five true false true true true))))
       (b.mul 8240 (b.positive b.gap)))
       (b.mul 27160 (b.positive (b.level 0))))
       (b.mul 5560 (b.positive (b.level 1))))
       (b.mul 8200 (b.positive (b.level 2))))
       (b.mul 88960 (b.positive (b.level 3))))
       (b.mul 41560 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,23,3,-,12
def diagram29 : Diagram :=
  (five (five false false false false true) (five false false true true false) (five false false false true false) (five false false false false false) (five false true true false false))
theorem reject29 (b : Problem r x y p q a diagram29) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 30 (b.joint (five true false false false false)))
       (b.mul 45 (b.joint (five false false false false true))))
       (b.mul 20 (b.partialCost (five true true false false true))))
       (b.mul 180 (b.joint (five true false false true true))))
       (b.mul 75 (b.joint (five false false true true true))))
       (b.mul 120 (b.joint (five true true true true true))))
       (b.mul 96 (b.positive b.gap)))
       (b.mul 280 (b.positive (b.level 0))))
       (b.mul 100 (b.positive (b.level 2))))
       (b.mul 1000 (b.positive (b.level 3))))
       (b.mul 400 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,-,34,4,01
def diagram30 : Diagram :=
  (five (five false false false false false) (five false false false false false) (five false false false true true) (five false false false false true) (five true true false false false))
theorem reject30 (b : Problem r x y p q a diagram30) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2265 (b.joint (five true true true false false)))
       (b.mul 4035 (b.joint (five true true false true false))))
       (b.mul 6450 (b.partialCost (five false false true true false))))
       (b.mul 2280 (b.joint (five true true true true true))))
       (b.mul 1512 (b.positive b.gap)))
       (b.mul 13220 (b.positive (b.level 0))))
       (b.mul 13220 (b.positive (b.level 1))))
       (b.mul 3540 (b.positive (b.level 2))))
       (b.mul 5900 (b.positive (b.level 3))))
       (b.mul 7550 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,34,34,4,0
def diagram31 : Diagram :=
  (five (five false false false false false) (five false false false true true) (five false false false true true) (five false false false false true) (five true false false false false))
theorem reject31 (b : Problem r x y p q a diagram31) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 279 (b.joint (five false true false false false)))
       (b.mul 3600 (b.partialCost (five false true true false false))))
       (b.mul 1035 (b.joint (five true false true true false))))
       (b.mul 3710 (b.partialCost (five false true true true false))))
       (b.mul 1134 (b.joint (five true false false true true))))
       (b.mul 756 (b.joint (five true true false true true))))
       (b.mul 13320 (b.positive (b.level 0))))
       (b.mul 1380 (b.positive (b.level 1))))
       (b.mul 1380 (b.positive (b.level 2))))
       (b.mul 3900 (b.positive (b.level 3))))
       (b.mul 3330 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
