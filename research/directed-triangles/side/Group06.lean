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

-- Successor lists 34,2,3,-,1
def diagram48 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false true false) (five false false false false false) (five false true false false false))
theorem reject48 (b : Problem r x y p q a diagram48) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 8178 (b.joint (five false true false true false)))
       (b.mul 1744 (b.joint (five true true false false true))))
       (b.mul 1080 (b.partialCost (five true true false false true))))
       (b.mul 8194 (b.joint (five false true true false true))))
       (b.mul 3318 (b.joint (five false false false true true))))
       (b.mul 2228 (b.joint (five false true false true true))))
       (b.mul 5351 (b.joint (five true true true true true))))
       (b.mul 4200 (b.positive b.gap)))
       (b.mul 2460 (b.positive (b.level 0))))
       (b.mul 27260 (b.positive (b.level 1))))
       (b.mul 11060 (b.positive (b.level 2))))
       (b.mul 52280 (b.positive (b.level 3))))
       (b.mul 20780 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,3,4,1
def diagram49 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false true false) (five false false false false true) (five false true false false false))
theorem reject49 (b : Problem r x y p q a diagram49) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 60 (b.partialCost (five true false false false false)))
       (b.mul 7 (b.joint (five false false true true false))))
       (b.mul 7 (b.joint (five false true true false true))))
       (b.mul 7 (b.joint (five false true false true true))))
       (b.mul 6 (b.joint (five false true true true true))))
       (b.mul 45 (b.positive (b.level 1))))
       (b.mul 45 (b.positive (b.level 2))))
       (b.mul 45 (b.positive (b.level 3))))
       (b.mul 45 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,3,-,12
def diagram50 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false true false) (five false false false false false) (five false true true false false))
theorem reject50 (b : Problem r x y p q a diagram50) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1749 (b.joint (five false true false false false)))
       (b.mul 540 (b.sink 3)))
       (b.mul 384 (b.joint (five false false true true false))))
       (b.mul 51 (b.joint (five false true true true false))))
       (b.mul 2640 (b.partialCost (five false false false false true))))
       (b.mul 3300 (b.partialCost (five true true false false true))))
       (b.mul 65 (b.joint (five false true true false true))))
       (b.mul 1315 (b.joint (five false true false true true))))
       (b.mul 4240 (b.positive (b.level 1))))
       (b.mul 3040 (b.positive (b.level 2))))
       (b.mul 12160 (b.positive (b.level 3))))
       (b.mul 1840 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,2,1
def diagram51 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false false true false false) (five false true false false false))
theorem reject51 (b : Problem r x y p q a diagram51) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 720 (b.joint (five false true false false false)))
       (b.mul 798 (b.joint (five true false true false false))))
       (b.mul 10848 (b.joint (five false false false false true))))
       (b.mul 11922 (b.joint (five true false true false true))))
       (b.mul 3600 (b.partialCost (five true false false true true))))
       (b.mul 12375 (b.joint (five true true true true true))))
       (b.mul 7440 (b.positive b.gap)))
       (b.mul 21060 (b.positive (b.level 0))))
       (b.mul 5060 (b.positive (b.level 1))))
       (b.mul 80960 (b.positive (b.level 2))))
       (b.mul 4100 (b.positive (b.level 3))))
       (b.mul 34460 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,24,1
def diagram52 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false false true false true) (five false true false false false))
theorem reject52 (b : Problem r x y p q a diagram52) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 276 (b.joint (five true false false false false)))
       (b.mul 350 (b.joint (five true false false false true))))
       (b.mul 370 (b.joint (five false false true false true))))
       (b.mul 176 (b.joint (five false true true false true))))
       (b.mul 514 (b.joint (five true true true false true))))
       (b.mul 90 (b.joint (five false false true true true))))
       (b.mul 315 (b.joint (five true true true true true))))
       (b.mul 252 (b.positive b.gap)))
       (b.mul 1520 (b.positive (b.level 0))))
       (b.mul 920 (b.positive (b.level 1))))
       (b.mul 3620 (b.positive (b.level 2))))
       (b.mul 120 (b.positive (b.level 3))))
       (b.mul 2000 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,2,13
def diagram53 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false false true false false) (five false true false true false))
theorem reject53 (b : Problem r x y p q a diagram53) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 8540 (b.partialCost (five true false false false false)))
       (b.mul 69760 (b.partialCost (five true true false false false))))
       (b.mul 10602 (b.joint (five true false true false false))))
       (b.mul 96400 (b.partialCost (five true false false false true))))
       (b.mul 52182 (b.joint (five false false true false true))))
       (b.mul 12618 (b.joint (five true false true true true))))
       (b.mul 21645 (b.joint (five true true true true true))))
       (b.mul 59820 (b.positive (b.level 0))))
       (b.mul 28860 (b.positive (b.level 1))))
       (b.mul 321300 (b.positive (b.level 2))))
       (b.mul 58680 (b.positive (b.level 3))))
       (b.mul 115260 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,234,-,4,2
def diagram54 : Diagram :=
  (five (five false false false true true) (five false false true true true) (five false false false false false) (five false false false false true) (five false false true false false))
theorem reject54 (b : Problem r x y p q a diagram54) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 660 (b.partialCost (five true false false false false)))
       (b.mul 345 (b.joint (five true false false true false))))
       (b.mul 960 (b.partialCost (five true false false true false))))
       (b.mul 96 (b.joint (five false false true false true))))
       (b.mul 450 (b.joint (five false false true true true))))
       (b.mul 460 (b.positive (b.level 0))))
       (b.mul 3040 (b.positive (b.level 2))))
       (b.mul 1060 (b.positive (b.level 3))))
       (b.mul 760 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,23,-,2,1
def diagram55 : Diagram :=
  (five (five false false false true true) (five false false true true false) (five false false false false false) (five false false true false false) (five false true false false false))
theorem reject55 (b : Problem r x y p q a diagram55) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 978 (b.joint (five true false false false false)))
       (b.mul 6342 (b.joint (five true false false false true))))
       (b.mul 2445 (b.joint (five false true false false true))))
       (b.mul 5883 (b.joint (five false false true false true))))
       (b.mul 3000 (b.partialCost (five true false false true true))))
       (b.mul 3075 (b.joint (five true false true true true))))
       (b.mul 5700 (b.joint (five true true true true true))))
       (b.mul 4560 (b.positive b.gap)))
       (b.mul 13860 (b.positive (b.level 0))))
       (b.mul 3260 (b.positive (b.level 1))))
       (b.mul 52160 (b.positive (b.level 2))))
       (b.mul 4100 (b.positive (b.level 3))))
       (b.mul 23660 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
