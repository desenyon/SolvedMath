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

-- Successor lists -,4,4,-,3
def diagram00 : Diagram :=
  (five (five false false false false false) (five false false false false true) (five false false false false true) (five false false false false false) (five false false false true false))
theorem reject00 (b : Problem r x y p q a diagram00) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 492 (b.partialCost (five false true true false false)))
       (b.mul 3078 (b.sink 3)))
       (b.mul 721 (b.joint (five true false true true false))))
       (b.mul 825 (b.joint (five true true false false true))))
       (b.mul 36 (b.joint (five true true false true true))))
       (b.mul 140 (b.joint (five true false true true true))))
       (b.mul 425 (b.joint (five true true true true true))))
       (b.mul 88 (b.positive b.gap)))
       (b.mul 3044 (b.positive (b.level 0))))
       (b.mul 1568 (b.positive (b.level 1))))
       (b.mul 1568 (b.positive (b.level 2))))
       (b.mul 3668 (b.positive (b.level 3))))
       (b.mul 2870 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists -,-,34,4,1
def diagram01 : Diagram :=
  (five (five false false false false false) (five false false false false false) (five false false false true true) (five false false false false true) (five false true false false false))
theorem reject01 (b : Problem r x y p q a diagram01) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2254350 (b.sink 1))
       (b.mul 803220 (b.partialCost (five false false true false false))))
       (b.mul 490380 (b.partialCost (five true false true false false))))
       (b.mul 594335 (b.joint (five true true false true false))))
       (b.mul 417585 (b.joint (five true false false false true))))
       (b.mul 106050 (b.joint (five true true false false true))))
       (b.mul 287665 (b.joint (five true true false true true))))
       (b.mul 944890 (b.joint (five true true true true true))))
       (b.mul 214952 (b.positive b.gap)))
       (b.mul 3311260 (b.positive (b.level 0))))
       (b.mul 3721900 (b.positive (b.level 1))))
       (b.mul 901600 (b.positive (b.level 2))))
       (b.mul 2077600 (b.positive (b.level 3))))
       (b.mul 2607850 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,4,4,-,3
def diagram02 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false false true) (five false false false false false) (five false false false true false))
theorem reject02 (b : Problem r x y p q a diagram02) : False := by
  rcases b.merge (five true false true false false) with h0|h0
  · rcases b.merge (five false true false false false) with h1|h1
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 59745 (b.joint (five true false true false false)))
           (b.mul 35200 (b.partialCost (five true false true false false))))
           (b.mul 40545 (b.joint (five false true true false false))))
           (b.mul 555180 (b.sink 3)))
           (b.mul 40545 (b.joint (five true true false true false))))
           (b.mul 48589 (b.joint (five false false false true true))))
           (b.mul 133720 (b.positive (b.level 0))))
           (b.mul 239320 (b.positive (b.level 1))))
           (b.mul 133720 (b.positive (b.level 2))))
           (b.mul 751120 (b.positive (b.level 3))))
           (b.mul 384580 (b.positive (b.level 4))))
           (b.mul 52480 (b.negative b.gap)))
           (b.mul 131200 h1))
      decide +kernel
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 225 (b.joint (five false true false false false)))
           (b.mul 4989 (b.joint (five true false true false false))))
           (b.mul 8734 (b.partialCost (five true false true false false))))
           (b.mul 33314 (b.sink 3)))
           (b.mul 1392 (b.joint (five true true true true true))))
           (b.mul 18158 (b.positive (b.level 0))))
           (b.mul 2156 (b.positive (b.level 1))))
           (b.mul 18158 (b.positive (b.level 2))))
           (b.mul 57644 (b.positive (b.level 3))))
           (b.mul 28886 (b.positive (b.level 4))))
           (b.mul 3860 (b.negative b.gap)))
           (b.mul 9650 h0))
           (b.mul 42204 h1))
      decide +kernel
  · rcases b.merge (five true true true false false) with h1|h1
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 5211 (b.joint (five false true false false false)))
           (b.mul 1130 (b.partialCost (five false true false false false))))
           (b.mul 12631 (b.partialCost (five true true false false false))))
           (b.mul 2295 (b.joint (five false true true false false))))
           (b.mul 12631 (b.partialCost (five false true true false false))))
           (b.mul 26078 (b.sink 3)))
           (b.mul 2295 (b.joint (five true true false true false))))
           (b.mul 12900 (b.positive (b.level 0))))
           (b.mul 22908 (b.positive (b.level 1))))
           (b.mul 12900 (b.positive (b.level 2))))
           (b.mul 77736 (b.positive (b.level 3))))
           (b.mul 34194 (b.positive (b.level 4))))
           (b.mul 3936 (b.negative b.gap)))
           (b.mul 51291 h0))
           (b.mul 9840 h1))
      decide +kernel
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 50 (b.joint (five true true false true false)))
           (b.mul 50 (b.joint (five false true true true false))))
           (b.mul 10 (b.joint (five false false false true true))))
           (b.mul 50 (b.joint (five true false true true true))))
           (b.mul 145 (b.joint (five true true true true true))))
           (b.mul 58 (b.positive b.gap)))
           (b.mul 230 (b.positive (b.level 0))))
           (b.mul 230 (b.positive (b.level 1))))
           (b.mul 230 (b.positive (b.level 2))))
           (b.mul 1670 (b.positive (b.level 3))))
           (b.mul 200 (b.positive (b.level 4))))
           (b.mul 2040 h1))
      decide +kernel

-- Successor lists 4,4,-,-,23
def diagram03 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false false false) (five false false false false false) (five false false true true false))
theorem reject03 (b : Problem r x y p q a diagram03) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2550 (b.partialCost (five true true false false false)))
       (b.mul 525 (b.joint (five false false true true false))))
       (b.mul 1495 (b.joint (five true true true true false))))
       (b.mul 488 (b.positive b.gap)))
       (b.mul 1180 (b.positive (b.level 0))))
       (b.mul 1180 (b.positive (b.level 1))))
       (b.mul 3580 (b.positive (b.level 2))))
       (b.mul 3580 (b.positive (b.level 3))))
       (b.mul 1750 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,4,3,-,3
def diagram04 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false true false) (five false false false false false) (five false false false true false))
theorem reject04 (b : Problem r x y p q a diagram04) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6 (b.joint (five false true false false false)))
       (b.mul 40 (b.partialCost (five true true true false false))))
       (b.mul 6 (b.joint (five true false false true false))))
       (b.mul 9 (b.joint (five true true false true false))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 3))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,4,34,-,3
def diagram05 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false true true) (five false false false false false) (five false false false true false))
theorem reject05 (b : Problem r x y p q a diagram05) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 40 (b.partialCost (five true true false false false)))
       (b.mul 6 (b.joint (five true false false true false))))
       (b.mul 6 (b.joint (five false true false true false))))
       (b.mul 9 (b.joint (five true true false true true))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 3))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,4,3,-,2
def diagram06 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject06 (b : Problem r x y p q a diagram06) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 5980 (b.partialCost (five true true false false false)))
       (b.mul 1220 (b.partialCost (five true true false true false))))
       (b.mul 1650 (b.joint (five false true false true true))))
       (b.mul 2100 (b.joint (five true false true true true))))
       (b.mul 450 (b.joint (five false true true true true))))
       (b.mul 625 (b.joint (five true true true true true))))
       (b.mul 428 (b.positive b.gap)))
       (b.mul 2920 (b.positive (b.level 0))))
       (b.mul 2920 (b.positive (b.level 1))))
       (b.mul 3520 (b.positive (b.level 2))))
       (b.mul 10300 (b.positive (b.level 3))))
       (b.mul 7000 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,4,3,-,23
def diagram07 : Diagram :=
  (five (five false false false false true) (five false false false false true) (five false false false true false) (five false false false false false) (five false false true true false))
theorem reject07 (b : Problem r x y p q a diagram07) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 90 (b.joint (five true true false false false)))
       (b.mul 150 (b.partialCost (five true true true false false))))
       (b.mul 90 (b.sink 3)))
       (b.mul 31 (b.joint (five false false false false true))))
       (b.mul 5 (b.joint (five false false false true true))))
       (b.mul 120 (b.positive (b.level 0))))
       (b.mul 120 (b.positive (b.level 1))))
       (b.mul 480 (b.positive (b.level 3))))
       (b.mul 120 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
