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

-- Successor lists 4,34,-,24,2
def diagram16 : Diagram :=
  (five (five false false false false true) (five false false false true true) (five false false false false false) (five false false true false true) (five false false true false false))
theorem reject16 (b : Problem r x y p q a diagram16) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 11 (b.joint (five false true false false false)))
       (b.mul 120 (b.partialCost (five true true false false false))))
       (b.mul 43 (b.joint (five true false true false false))))
       (b.mul 240 (b.partialCost (five true true false true false))))
       (b.mul 11 (b.joint (five false false false false true))))
       (b.mul 92 (b.joint (five true true false false true))))
       (b.mul 32 (b.joint (five false true true false true))))
       (b.mul 180 (b.positive (b.level 0))))
       (b.mul 180 (b.positive (b.level 1))))
       (b.mul 720 (b.positive (b.level 2))))
       (b.mul 180 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,34,-,2,23
def diagram17 : Diagram :=
  (five (five false false false false true) (five false false false true true) (five false false false false false) (five false false true false false) (five false false true true false))
theorem reject17 (b : Problem r x y p q a diagram17) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 53460 (b.joint (five true false false false false)))
       (b.mul 23760 (b.partialCost (five false true false false false))))
       (b.mul 153233 (b.joint (five true true false false false))))
       (b.mul 991440 (b.partialCost (five true true false false false))))
       (b.mul 94843 (b.joint (five false false false true false))))
       (b.mul 319200 (b.partialCost (five true true false true false))))
       (b.mul 58193 (b.joint (five false false false false true))))
       (b.mul 309350 (b.joint (five true true true false true))))
       (b.mul 26927 (b.joint (five true true false true true))))
       (b.mul 723960 (b.positive (b.level 0))))
       (b.mul 652680 (b.positive (b.level 1))))
       (b.mul 2590920 (b.positive (b.level 2))))
       (b.mul 162360 (b.positive (b.level 3))))
       (b.mul 525960 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,3,-,12
def diagram18 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false true false) (five false false false false false) (five false true true false false))
theorem reject18 (b : Problem r x y p q a diagram18) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 60 (b.joint (five true false true false false)))
       (b.mul 270 (b.joint (five false false false false true))))
       (b.mul 75 (b.joint (five true true false false true))))
       (b.mul 15 (b.joint (five true false true false true))))
       (b.mul 315 (b.joint (five true false false true true))))
       (b.mul 280 (b.joint (five true true true true true))))
       (b.mul 224 (b.positive b.gap)))
       (b.mul 620 (b.positive (b.level 0))))
       (b.mul 100 (b.positive (b.level 1))))
       (b.mul 100 (b.positive (b.level 2))))
       (b.mul 2200 (b.positive (b.level 3))))
       (b.mul 900 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,-,2,13
def diagram19 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false false) (five false true false true false))
theorem reject19 (b : Problem r x y p q a diagram19) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1950 (b.sink 2))
       (b.mul 1593 (b.joint (five true false true false false))))
       (b.mul 1080 (b.joint (five true true true true false))))
       (b.mul 793 (b.joint (five true true false false true))))
       (b.mul 87 (b.joint (five false true true false true))))
       (b.mul 561 (b.joint (five false true true true true))))
       (b.mul 179 (b.joint (five true true true true true))))
       (b.mul 4860 (b.positive (b.level 0))))
       (b.mul 3600 (b.positive (b.level 1))))
       (b.mul 6660 (b.positive (b.level 2))))
       (b.mul 5310 (b.positive (b.level 3))))
       (b.mul 2160 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,4,2,1
def diagram20 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false true) (five false false true false false) (five false true false false false))
theorem reject20 (b : Problem r x y p q a diagram20) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 5400 (b.partialCost (five true false false false false)))
       (b.mul 580 (b.partialCost (five true false true false false))))
       (b.mul 396 (b.joint (five true true false true false))))
       (b.mul 909 (b.joint (five true false true true true))))
       (b.mul 1476 (b.joint (five false true true true true))))
       (b.mul 1740 (b.positive (b.level 0))))
       (b.mul 4920 (b.positive (b.level 1))))
       (b.mul 3180 (b.positive (b.level 2))))
       (b.mul 4920 (b.positive (b.level 3))))
       (b.mul 4920 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,-,2,12
def diagram21 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false false) (five false true true false false))
theorem reject21 (b : Problem r x y p q a diagram21) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2625 (b.partialCost (five true true false false false)))
       (b.mul 540 (b.joint (five true false true false false))))
       (b.mul 2085 (b.joint (five true true true false false))))
       (b.mul 120 (b.partialCost (five true true false true false))))
       (b.mul 1350 (b.joint (five true true true true false))))
       (b.mul 1570 (b.joint (five true true true true true))))
       (b.mul 1256 (b.positive b.gap)))
       (b.mul 5300 (b.positive (b.level 0))))
       (b.mul 4580 (b.positive (b.level 1))))
       (b.mul 10500 (b.positive (b.level 2))))
       (b.mul 1800 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 4,3,-,2,123
def diagram22 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false false) (five false true true true false))
theorem reject22 (b : Problem r x y p q a diagram22) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1080 (b.joint (five true false false false false)))
       (b.mul 2550 (b.sink 2)))
       (b.mul 1470 (b.joint (five true true true false false))))
       (b.mul 865 (b.joint (five true true false true false))))
       (b.mul 240 (b.partialCost (five true true false true false))))
       (b.mul 1835 (b.joint (five true true true true false))))
       (b.mul 1340 (b.joint (five true true true true true))))
       (b.mul 1072 (b.positive b.gap)))
       (b.mul 7000 (b.positive (b.level 0))))
       (b.mul 5560 (b.positive (b.level 1))))
       (b.mul 10200 (b.positive (b.level 2))))
       (b.mul 3600 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 4,4,-,12,2
def diagram23 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false false false) (five false true true false false) (five false false true false false))
theorem reject23 (b : Problem r x y p q a diagram23) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6 (b.joint (five true false true false false)))
       (b.mul 6 (b.joint (five false true true false false))))
       (b.mul 9 (b.joint (five true true true false false))))
       (b.mul 40 (b.partialCost (five true true false true false))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
