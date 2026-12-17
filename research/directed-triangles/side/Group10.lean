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

-- Successor lists -,23,3,0,0123
def diagram80 : Diagram :=
  (five (five false false false false false) (five false false true true false) (five false false false true false) (five true false false false false) (five true true true true false))
theorem reject80 (b : Problem r x y p q a diagram80) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 660 (b.partialCost (five false true false false false)))
       (b.mul 386 (b.joint (five false false true false false))))
       (b.mul 160 (b.joint (five true false true false false))))
       (b.mul 960 (b.partialCost (five false true true false false))))
       (b.mul 96 (b.joint (five true true false true false))))
       (b.mul 249 (b.joint (five true true true true false))))
       (b.mul 3040 (b.positive (b.level 0))))
       (b.mul 460 (b.positive (b.level 1))))
       (b.mul 1060 (b.positive (b.level 2))))
       (b.mul 760 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 2,3,1,0,0123
def diagram81 : Diagram :=
  (five (five false false true false false) (five false false false true false) (five false true false false false) (five true false false false false) (five true true true true false))
theorem reject81 (b : Problem r x y p q a diagram81) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 3 (b.joint (five true false false false false)))
       (b.mul 9 (b.joint (five true true true false false))))
       (b.mul 9 (b.joint (five true true false true false))))
       (b.mul 9 (b.joint (five true false true true false))))
       (b.mul 12 (b.joint (five false true true true false))))
       (b.mul 40 (b.positive (b.level 0))))
       (b.mul 40 (b.positive (b.level 1))))
       (b.mul 40 (b.positive (b.level 2))))
       (b.mul 40 (b.positive (b.level 3))))
  decide +kernel


end Triangle.Strict.Five
