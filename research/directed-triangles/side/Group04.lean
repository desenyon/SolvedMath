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

-- Successor lists -,34,4,2,0
def diagram32 : Diagram :=
  (five (five false false false false false) (five false false false true true) (five false false false false true) (five false false true false false) (five true false false false false))
theorem reject32 (b : Problem r x y p q a diagram32) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 500 (b.joint (five true false true false false)))
       (b.mul 2905 (b.joint (five true false true true false))))
       (b.mul 345 (b.joint (five true true true true false))))
       (b.mul 570 (b.joint (five true false false false true))))
       (b.mul 1680 (b.joint (five true true false false true))))
       (b.mul 825 (b.joint (five true false true true true))))
       (b.mul 276 (b.positive b.gap)))
       (b.mul 8640 (b.positive (b.level 0))))
       (b.mul 2240 (b.positive (b.level 1))))
       (b.mul 5640 (b.positive (b.level 2))))
       (b.mul 8500 (b.positive (b.level 3))))
       (b.mul 7500 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,34,4,24,0
def diagram33 : Diagram :=
  (five (five false false false false false) (five false false false true true) (five false false false false true) (five false false true false true) (five true false false false false))
theorem reject33 (b : Problem r x y p q a diagram33) : False := by
  rcases b.merge (five false true true false false) with h0|h0
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 133970 (b.joint (five true false false false false)))
         (b.mul 4982910 (b.sink 0)))
         (b.mul 382500 (b.partialCost (five false true false false false))))
         (b.mul 298215 (b.joint (five false false true false false))))
         (b.mul 1528680 (b.partialCost (five false true true false false))))
         (b.mul 1085341 (b.joint (five false false false false true))))
         (b.mul 129465 (b.joint (five false true false false true))))
         (b.mul 230625 (b.joint (five true false false true true))))
         (b.mul 6836280 (b.positive (b.level 0))))
         (b.mul 2713020 (b.positive (b.level 1))))
         (b.mul 2938020 (b.positive (b.level 2))))
         (b.mul 307500 (b.positive (b.level 3))))
         (b.mul 5519670 (b.positive (b.level 4))))
         (b.mul 1016160 (b.negative b.gap)))
         (b.mul 2540400 h0))
    decide +kernel
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 8588 (b.sink 0))
         (b.mul 5391 (b.joint (five false false true false false))))
         (b.mul 2475 (b.joint (five false true false true false))))
         (b.mul 16173 (b.partialCost (five false true false true false))))
         (b.mul 4311 (b.joint (five false false true true false))))
         (b.mul 7651 (b.partialCost (five false true true true false))))
         (b.mul 3195 (b.joint (five true true true true true))))
         (b.mul 76128 (b.positive (b.level 0))))
         (b.mul 7560 (b.positive (b.level 1))))
         (b.mul 17196 (b.positive (b.level 2))))
         (b.mul 13308 (b.positive (b.level 3))))
         (b.mul 19032 (b.positive (b.level 4))))
         (b.mul 27387 h0))
    decide +kernel

-- Successor lists -,4,4,12,0
def diagram34 : Diagram :=
  (five (five false false false false false) (five false false false false true) (five false false false false true) (five false true true false false) (five true false false false false))
theorem reject34 (b : Problem r x y p q a diagram34) : False := by
  rcases b.merge (five false false true true false) with h0|h0
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 789960 (b.sink 0))
         (b.mul 90362 (b.joint (five false true true false false))))
         (b.mul 12670 (b.joint (five true true true false false))))
         (b.mul 44550 (b.partialCost (five false true false true false))))
         (b.mul 46242 (b.joint (five true true false true false))))
         (b.mul 304353 (b.joint (five true false true true false))))
         (b.mul 282411 (b.joint (five false true false false true))))
         (b.mul 1604010 (b.positive (b.level 0))))
         (b.mul 575580 (b.positive (b.level 1))))
         (b.mul 709230 (b.positive (b.level 2))))
         (b.mul 633510 (b.positive (b.level 3))))
         (b.mul 1125210 (b.positive (b.level 4))))
         (b.mul 66420 (b.negative b.gap)))
         (b.mul 166050 h0))
    decide +kernel
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 107070 (b.sink 0))
         (b.mul 25668 (b.joint (five false false true false false))))
         (b.mul 13675 (b.joint (five false true true false false))))
         (b.mul 9185 (b.joint (five true true true false false))))
         (b.mul 30528 (b.joint (five false true false true false))))
         (b.mul 8910 (b.partialCost (five false true false true false))))
         (b.mul 9702 (b.joint (five false true true true true))))
         (b.mul 269880 (b.positive (b.level 0))))
         (b.mul 84120 (b.positive (b.level 1))))
         (b.mul 77640 (b.positive (b.level 2))))
         (b.mul 53640 (b.positive (b.level 3))))
         (b.mul 107700 (b.positive (b.level 4))))
         (b.mul 33210 h0))
    decide +kernel

-- Successor lists -,4,4,124,0
def diagram35 : Diagram :=
  (five (five false false false false false) (five false false false false true) (five false false false false true) (five false true true false true) (five true false false false false))
theorem reject35 (b : Problem r x y p q a diagram35) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1269 (b.joint (five true false false false false)))
       (b.mul 2520 (b.partialCost (five false true false true false))))
       (b.mul 2520 (b.partialCost (five false false true true false))))
       (b.mul 225 (b.joint (five true false true true false))))
       (b.mul 10300 (b.partialCost (five false true true true false))))
       (b.mul 4545 (b.joint (five true true true false true))))
       (b.mul 225 (b.joint (five true true false true true))))
       (b.mul 26640 (b.positive (b.level 0))))
       (b.mul 6360 (b.positive (b.level 1))))
       (b.mul 6360 (b.positive (b.level 2))))
       (b.mul 600 (b.positive (b.level 3))))
       (b.mul 6660 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,23,3,4,0
def diagram36 : Diagram :=
  (five (five false false false false false) (five false false true true false) (five false false false true false) (five false false false false true) (five true false false false false))
theorem reject36 (b : Problem r x y p q a diagram36) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 50610 (b.partialCost (five false true false false false)))
       (b.mul 36120 (b.partialCost (five true true false false false))))
       (b.mul 224460 (b.partialCost (five false true true false false))))
       (b.mul 11670 (b.joint (five true false false true false))))
       (b.mul 36445 (b.joint (five true true false true false))))
       (b.mul 1620 (b.joint (five true false true true false))))
       (b.mul 27785 (b.joint (five true true true true false))))
       (b.mul 27785 (b.joint (five true true false true true))))
       (b.mul 134340 (b.joint (five true false true true true))))
       (b.mul 22228 (b.positive b.gap)))
       (b.mul 465860 (b.positive (b.level 0))))
       (b.mul 85640 (b.positive (b.level 1))))
       (b.mul 181280 (b.positive (b.level 2))))
       (b.mul 310820 (b.positive (b.level 3))))
       (b.mul 179120 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,23,34,4,0
def diagram37 : Diagram :=
  (five (five false false false false false) (five false false true true false) (five false false false true true) (five false false false false true) (five true false false false false))
theorem reject37 (b : Problem r x y p q a diagram37) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 5948 (b.joint (five true false false false false)))
       (b.mul 12810 (b.sink 0)))
       (b.mul 1423 (b.joint (five false true true false false))))
       (b.mul 23760 (b.partialCost (five false true true false false))))
       (b.mul 17623 (b.joint (five true true false true false))))
       (b.mul 10468 (b.joint (five false false true true true))))
       (b.mul 529 (b.joint (five true true true true true))))
       (b.mul 83340 (b.positive (b.level 0))))
       (b.mul 26100 (b.positive (b.level 1))))
       (b.mul 16560 (b.positive (b.level 2))))
       (b.mul 38160 (b.positive (b.level 3))))
       (b.mul 40410 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,3,4,0
def diagram38 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true false) (five false false false false true) (five true false false false false))
theorem reject38 (b : Problem r x y p q a diagram38) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 75 (b.partialCost (five false true true false false)))
       (b.mul 2475 (b.joint (five true false true true false))))
       (b.mul 1395 (b.joint (five true false false false true))))
       (b.mul 75 (b.joint (five true true true false true))))
       (b.mul 435 (b.joint (five true false true true true))))
       (b.mul 670 (b.joint (five true true true true true))))
       (b.mul 74 (b.positive b.gap)))
       (b.mul 6660 (b.positive (b.level 0))))
       (b.mul 870 (b.positive (b.level 1))))
       (b.mul 4750 (b.positive (b.level 2))))
       (b.mul 4650 (b.positive (b.level 3))))
       (b.mul 4950 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,34,4,0
def diagram39 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true true) (five false false false false true) (five true false false false false))
theorem reject39 (b : Problem r x y p q a diagram39) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 224780 (b.sink 0))
       (b.mul 21834 (b.joint (five true false true false false))))
       (b.mul 300960 (b.partialCost (five false true true false false))))
       (b.mul 135 (b.joint (five true false false true false))))
       (b.mul 91080 (b.partialCost (five false true false true false))))
       (b.mul 47610 (b.joint (five true true false true false))))
       (b.mul 117189 (b.joint (five false false false true true))))
       (b.mul 87876 (b.joint (five false false true true true))))
       (b.mul 1093680 (b.positive (b.level 0))))
       (b.mul 63480 (b.positive (b.level 1))))
       (b.mul 146280 (b.positive (b.level 2))))
       (b.mul 337080 (b.positive (b.level 3))))
       (b.mul 273420 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
