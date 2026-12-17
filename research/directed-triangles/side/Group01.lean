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

-- Successor lists 4,-,3,4,1
def diagram08 : Diagram :=
  (five (five false false false false true) (five false false false false false) (five false false false true false) (five false false false false true) (five false true false false false))
theorem reject08 (b : Problem r x y p q a diagram08) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 15660 (b.partialCost (five true false false false false)))
       (b.mul 316440 (b.partialCost (five true false true false false))))
       (b.mul 8786 (b.joint (five false false true true false))))
       (b.mul 332850 (b.partialCost (five true false true true false))))
       (b.mul 22653 (b.joint (five true true true true false))))
       (b.mul 68931 (b.joint (five true true true false true))))
       (b.mul 100116 (b.joint (five true true false true true))))
       (b.mul 126565 (b.joint (five false true true true true))))
       (b.mul 255600 (b.positive (b.level 0))))
       (b.mul 896940 (b.positive (b.level 1))))
       (b.mul 302580 (b.positive (b.level 2))))
       (b.mul 344160 (b.positive (b.level 3))))
       (b.mul 451170 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,-,34,4,1
def diagram09 : Diagram :=
  (five (five false false false false true) (five false false false false false) (five false false false true true) (five false false false false true) (five false true false false false))
theorem reject09 (b : Problem r x y p q a diagram09) : False := by
  rcases b.merge (five false false true true false) with h0|h0
  · rcases b.merge (five true false false true false) with h1|h1
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 491445 (b.joint (five true false false false false)))
           (b.mul 2940970 (b.sink 1)))
           (b.mul 614240 (b.partialCost (five true false true false false))))
           (b.mul 102705 (b.joint (five false false true true false))))
           (b.mul 463940 (b.partialCost (five false false true true false))))
           (b.mul 132938 (b.joint (five false false false false true))))
           (b.mul 418800 (b.joint (five false false false true true))))
           (b.mul 1528760 (b.positive (b.level 0))))
           (b.mul 4722080 (b.positive (b.level 1))))
           (b.mul 136940 (b.positive (b.level 2))))
           (b.mul 1568840 (b.positive (b.level 3))))
           (b.mul 2490770 (b.positive (b.level 4))))
           (b.mul 349400 (b.negative b.gap)))
           (b.mul 873500 h1))
      decide +kernel
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1445882 (b.sink 1))
           (b.mul 80772 (b.joint (five false false true false false))))
           (b.mul 2143521 (b.partialCost (five true false true false false))))
           (b.mul 176733 (b.joint (five true true true false false))))
           (b.mul 383997 (b.joint (five false false true true false))))
           (b.mul 840601 (b.partialCost (five false false true true false))))
           (b.mul 714507 (b.joint (five true true false true true))))
           (b.mul 1188320 (b.positive (b.level 0))))
           (b.mul 7549856 (b.positive (b.level 1))))
           (b.mul 1121936 (b.positive (b.level 2))))
           (b.mul 1731272 (b.positive (b.level 3))))
           (b.mul 2287364 (b.positive (b.level 4))))
           (b.mul 106640 (b.negative b.gap)))
           (b.mul 266600 h0))
           (b.mul 2455419 h1))
      decide +kernel
  · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 4166 (b.sink 1))
         (b.mul 660 (b.joint (five true true false false false))))
         (b.mul 2391 (b.partialCost (five true false true false false))))
         (b.mul 675 (b.partialCost (five true false false true false))))
         (b.mul 1170 (b.joint (five true false false true true))))
         (b.mul 897 (b.joint (five true true true true true))))
         (b.mul 3636 (b.positive (b.level 0))))
         (b.mul 15176 (b.positive (b.level 1))))
         (b.mul 1196 (b.positive (b.level 2))))
         (b.mul 2756 (b.positive (b.level 3))))
         (b.mul 3794 (b.positive (b.level 4))))
         (b.mul 5691 h0))
    decide +kernel

-- Successor lists 4,3,3,-,2
def diagram10 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject10 (b : Problem r x y p q a diagram10) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1374 (b.joint (five true true false false false)))
       (b.mul 1800 (b.partialCost (five true true false false true))))
       (b.mul 9474 (b.joint (five false false false true true))))
       (b.mul 9075 (b.joint (five true false false true true))))
       (b.mul 1701 (b.joint (five true true false true true))))
       (b.mul 3435 (b.joint (five true false true true true))))
       (b.mul 8750 (b.joint (five true true true true true))))
       (b.mul 7000 (b.positive b.gap)))
       (b.mul 20780 (b.positive (b.level 0))))
       (b.mul 4100 (b.positive (b.level 1))))
       (b.mul 4580 (b.positive (b.level 2))))
       (b.mul 73280 (b.positive (b.level 3))))
       (b.mul 31580 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,-,2,2
def diagram11 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false false) (five false false true false false))
theorem reject11 (b : Problem r x y p q a diagram11) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 900 (b.sink 2))
       (b.mul 990 (b.joint (five true true true false false))))
       (b.mul 6 (b.joint (five false true true true false))))
       (b.mul 6 (b.joint (five true true true false true))))
       (b.mul 6 (b.joint (five true false false true true))))
       (b.mul 653 (b.joint (five true true true true true))))
       (b.mul 520 (b.positive b.gap)))
       (b.mul 1340 (b.positive (b.level 0))))
       (b.mul 1340 (b.positive (b.level 1))))
       (b.mul 3920 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
       (b.mul 20 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,3,-,24,2
def diagram12 : Diagram :=
  (five (five false false false false true) (five false false false true false) (five false false false false false) (five false false true false true) (five false false true false false))
theorem reject12 (b : Problem r x y p q a diagram12) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 81 (b.joint (five false true false false false)))
       (b.mul 8314 (b.joint (five true true false false false))))
       (b.mul 7860 (b.partialCost (five true true false false false))))
       (b.mul 191 (b.joint (five true true true false false))))
       (b.mul 6 (b.joint (five true false false true false))))
       (b.mul 15 (b.joint (five false true false true false))))
       (b.mul 209 (b.joint (five true true true true false))))
       (b.mul 240 (b.joint (five true true false false true))))
       (b.mul 5475 (b.joint (five true true true true true))))
       (b.mul 4552 (b.positive b.gap)))
       (b.mul 11660 (b.positive (b.level 0))))
       (b.mul 11780 (b.positive (b.level 1))))
       (b.mul 34340 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
       (b.mul 320 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,34,3,-,2
def diagram13 : Diagram :=
  (five (five false false false false true) (five false false false true true) (five false false false true false) (five false false false false false) (five false false true false false))
theorem reject13 (b : Problem r x y p q a diagram13) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1945 (b.joint (five true false true false false)))
       (b.mul 311 (b.joint (five true false false true false))))
       (b.mul 1801 (b.joint (five false false false false true))))
       (b.mul 3090 (b.joint (five true true true false true))))
       (b.mul 8244 (b.joint (five true false false true true))))
       (b.mul 720 (b.partialCost (five true true false true true))))
       (b.mul 3695 (b.joint (five false false true true true))))
       (b.mul 2472 (b.positive b.gap)))
       (b.mul 14000 (b.positive (b.level 0))))
       (b.mul 7520 (b.positive (b.level 2))))
       (b.mul 35000 (b.positive (b.level 3))))
       (b.mul 18320 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,34,-,2,3
def diagram14 : Diagram :=
  (five (five false false false false true) (five false false false true true) (five false false false false false) (five false false true false false) (five false false false true false))
theorem reject14 (b : Problem r x y p q a diagram14) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 59124 (b.partialCost (five false true false false false)))
       (b.mul 418344 (b.partialCost (five true true false false false))))
       (b.mul 103572 (b.sink 2)))
       (b.mul 19710 (b.joint (five true false true false false))))
       (b.mul 77409 (b.joint (five true true true false true))))
       (b.mul 107444 (b.joint (five false false true true true))))
       (b.mul 103318 (b.joint (five true false true true true))))
       (b.mul 280584 (b.positive (b.level 0))))
       (b.mul 103212 (b.positive (b.level 1))))
       (b.mul 694296 (b.positive (b.level 2))))
       (b.mul 384012 (b.positive (b.level 3))))
       (b.mul 384228 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 4,34,-,2,2
def diagram15 : Diagram :=
  (five (five false false false false true) (five false false false true true) (five false false false false false) (five false false true false false) (five false false true false false))
theorem reject15 (b : Problem r x y p q a diagram15) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 18 (b.joint (five true true false false false)))
       (b.mul 40 (b.partialCost (five true true false false false))))
       (b.mul 80 (b.partialCost (five true true false true false))))
       (b.mul 18 (b.joint (five false false false false true))))
       (b.mul 27 (b.joint (five true true true false true))))
       (b.mul 60 (b.positive (b.level 0))))
       (b.mul 60 (b.positive (b.level 1))))
       (b.mul 240 (b.positive (b.level 2))))
       (b.mul 60 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
