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

-- Successor lists 3,24,4,12,0
def diagram72 : Diagram :=
  (five (five false false false true false) (five false false true false true) (five false false false false true) (five false true true false false) (five true false false false false))
theorem reject72 (b : Problem r x y p q a diagram72) : False := by
  rcases b.merge (five false true false false false) with h0|h0
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 12100 (b.partialCost (five false true false false false)))
         (b.mul 1122 (b.joint (five true true false false false))))
         (b.mul 3882 (b.joint (five false false true false false))))
         (b.mul 5490 (b.joint (five true false true true false))))
         (b.mul 3852 (b.joint (five false false false true true))))
         (b.mul 4053 (b.joint (five true true true true true))))
         (b.mul 28940 (b.positive (b.level 0))))
         (b.mul 9200 (b.positive (b.level 1))))
         (b.mul 17900 (b.positive (b.level 2))))
         (b.mul 20660 (b.positive (b.level 3))))
         (b.mul 26180 (b.positive (b.level 4))))
         (b.mul 920 (b.negative b.gap)))
         (b.mul 2300 h0))
    decide +kernel
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2 (b.joint (five true false true false false)))
         (b.mul 2 (b.joint (five false false false true false))))
         (b.mul 2 (b.joint (five false false false false true))))
         (b.mul 3 (b.joint (five true false true true true))))
         (b.mul 15 (b.positive (b.level 0))))
         (b.mul 15 (b.positive (b.level 2))))
         (b.mul 15 (b.positive (b.level 3))))
         (b.mul 15 (b.positive (b.level 4))))
         (b.mul 15 h0))
    decide +kernel

-- Successor lists 3,2,-,1,0123
def diagram73 : Diagram :=
  (five (five false false false true false) (five false false true false false) (five false false false false false) (five false true false false false) (five true true true true false))
theorem reject73 (b : Problem r x y p q a diagram73) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 4170 (b.joint (five true false true false false)))
       (b.mul 2700 (b.joint (five true false true true false))))
       (b.mul 5250 (b.joint (five false true true true false))))
       (b.mul 5175 (b.joint (five true true true true false))))
       (b.mul 240 (b.partialCost (five true false true true true))))
       (b.mul 1030 (b.joint (five true true true true true))))
       (b.mul 824 (b.positive b.gap)))
       (b.mul 16060 (b.positive (b.level 0))))
       (b.mul 13900 (b.positive (b.level 1))))
       (b.mul 23060 (b.positive (b.level 2))))
       (b.mul 17500 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 3,2,-,12,013
def diagram74 : Diagram :=
  (five (five false false false true false) (five false false true false false) (five false false false false false) (five false true true false false) (five true true false true false))
theorem reject74 (b : Problem r x y p q a diagram74) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 138 (b.joint (five true false false false false)))
       (b.mul 204 (b.sink 2)))
       (b.mul 24 (b.joint (five true false false false true))))
       (b.mul 90 (b.partialCost (five false true false false true))))
       (b.mul 45 (b.joint (five true true true true true))))
       (b.mul 276 (b.positive (b.level 0))))
       (b.mul 124 (b.positive (b.level 1))))
       (b.mul 612 (b.positive (b.level 2))))
       (b.mul 60 (b.positive (b.level 3))))
       (b.mul 92 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,34,0,0
def diagram75 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true true) (five true false false false false) (five true false false false false))
theorem reject75 (b : Problem r x y p q a diagram75) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6780 (b.sink 0))
       (b.mul 3993 (b.joint (five true false true false false))))
       (b.mul 1881 (b.joint (five false true true false false))))
       (b.mul 2004 (b.joint (five false true false true true))))
       (b.mul 561 (b.joint (five false false true true true))))
       (b.mul 48 (b.positive b.gap)))
       (b.mul 24100 (b.positive (b.level 0))))
       (b.mul 5100 (b.positive (b.level 1))))
       (b.mul 8500 (b.positive (b.level 2))))
       (b.mul 3340 (b.positive (b.level 3))))
       (b.mul 3340 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,34,04,0
def diagram76 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true true) (five true false false false true) (five true false false false false))
theorem reject76 (b : Problem r x y p q a diagram76) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 106920 (b.partialCost (five false true false false false)))
       (b.mul 55890 (b.joint (five false true true false false))))
       (b.mul 114480 (b.partialCost (five false true true false false))))
       (b.mul 38850 (b.partialCost (five false true true true false))))
       (b.mul 13581 (b.joint (five true false false false true))))
       (b.mul 15256 (b.joint (five false false true false true))))
       (b.mul 57644 (b.joint (five true false true false true))))
       (b.mul 3285 (b.joint (five true true true true true))))
       (b.mul 2628 (b.positive b.gap)))
       (b.mul 505620 (b.positive (b.level 0))))
       (b.mul 74520 (b.positive (b.level 1))))
       (b.mul 171720 (b.positive (b.level 2))))
       (b.mul 116550 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,3,0,02
def diagram77 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true false) (five true false false false false) (five true false true false false))
theorem reject77 (b : Problem r x y p q a diagram77) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1188 (b.partialCost (five false true false false false)))
       (b.mul 458 (b.joint (five false false true false false))))
       (b.mul 1056 (b.partialCost (five false true true false false))))
       (b.mul 396 (b.joint (five true true true false false))))
       (b.mul 136 (b.joint (five true false true true false))))
       (b.mul 9 (b.joint (five true true true true false))))
       (b.mul 216 (b.joint (five true false true true true))))
       (b.mul 4032 (b.positive (b.level 0))))
       (b.mul 540 (b.positive (b.level 1))))
       (b.mul 1620 (b.positive (b.level 2))))
       (b.mul 792 (b.positive (b.level 3))))
       (b.mul 288 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,234,3,0,023
def diagram78 : Diagram :=
  (five (five false false false false false) (five false false true true true) (five false false false true false) (five true false false false false) (five true false true true false))
theorem reject78 (b : Problem r x y p q a diagram78) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 128 (b.sink 0))
       (b.mul 450 (b.joint (five false false true false false))))
       (b.mul 832 (b.partialCost (five false true true false false))))
       (b.mul 316 (b.joint (five true true true false false))))
       (b.mul 96 (b.joint (five true false false true false))))
       (b.mul 29 (b.joint (five true true true true false))))
       (b.mul 660 (b.partialCost (five false true false false true))))
       (b.mul 3040 (b.positive (b.level 0))))
       (b.mul 460 (b.positive (b.level 1))))
       (b.mul 1060 (b.positive (b.level 2))))
       (b.mul 760 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists -,23,3,0,012
def diagram79 : Diagram :=
  (five (five false false false false false) (five false false true true false) (five false false false true false) (five true false false false false) (five true true true false false))
theorem reject79 (b : Problem r x y p q a diagram79) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 818 (b.sink 0))
       (b.mul 96 (b.joint (five true true false false false))))
       (b.mul 546 (b.joint (five false false true false false))))
       (b.mul 142 (b.partialCost (five false true true false false))))
       (b.mul 249 (b.joint (five false true true true false))))
       (b.mul 660 (b.partialCost (five false true false false true))))
       (b.mul 3040 (b.positive (b.level 0))))
       (b.mul 460 (b.positive (b.level 1))))
       (b.mul 1060 (b.positive (b.level 2))))
       (b.mul 760 (b.positive (b.level 3))))
  decide +kernel


end Triangle.Strict.Five
