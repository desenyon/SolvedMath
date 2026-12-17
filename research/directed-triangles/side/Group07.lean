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

-- Successor lists 34,23,-,2,13
def diagram56 : Diagram :=
  (five (five false false false true true) (five false false true true false) (five false false false false false) (five false false true false false) (five false true false true false))
theorem reject56 (b : Problem r x y p q a diagram56) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1980 (b.partialCost (five true true false false false)))
       (b.mul 288 (b.joint (five true false false true false))))
       (b.mul 2720 (b.partialCost (five true false false false true))))
       (b.mul 160 (b.partialCost (five true true false false true))))
       (b.mul 1638 (b.joint (five false false true false true))))
       (b.mul 747 (b.joint (five true false false true true))))
       (b.mul 1380 (b.positive (b.level 0))))
       (b.mul 9120 (b.positive (b.level 2))))
       (b.mul 2280 (b.positive (b.level 3))))
       (b.mul 3180 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,1,12
def diagram57 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false true false false false) (five false true true false false))
theorem reject57 (b : Problem r x y p q a diagram57) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 90 (b.joint (five true false false false false)))
       (b.mul 190 (b.joint (five false false false true false))))
       (b.mul 485 (b.joint (five true false false true false))))
       (b.mul 55 (b.joint (five true true false true false))))
       (b.mul 170 (b.joint (five false true true true false))))
       (b.mul 60 (b.partialCost (five true false false true true))))
       (b.mul 360 (b.joint (five true true true true true))))
       (b.mul 288 (b.positive b.gap)))
       (b.mul 840 (b.positive (b.level 0))))
       (b.mul 300 (b.positive (b.level 1))))
       (b.mul 3000 (b.positive (b.level 2))))
       (b.mul 1200 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 34,2,-,14,12
def diagram58 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false true false false true) (five false true true false false))
theorem reject58 (b : Problem r x y p q a diagram58) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 312660 (b.partialCost (five true false false false false)))
       (b.mul 146728 (b.sink 2)))
       (b.mul 40878 (b.joint (five true true true false false))))
       (b.mul 123415 (b.joint (five true false false true false))))
       (b.mul 130832 (b.partialCost (five true false false true false))))
       (b.mul 22142 (b.joint (five true true false true false))))
       (b.mul 75000 (b.partialCost (five true true false true false))))
       (b.mul 121583 (b.joint (five false false true true false))))
       (b.mul 63475 (b.joint (five false true false true true))))
       (b.mul 248580 (b.positive (b.level 0))))
       (b.mul 168660 (b.positive (b.level 1))))
       (b.mul 1210140 (b.positive (b.level 2))))
       (b.mul 440820 (b.positive (b.level 3))))
       (b.mul 176040 (b.positive (b.level 4))))
  decide +kernel

-- Successor lists 34,2,-,1,123
def diagram59 : Diagram :=
  (five (five false false false true true) (five false false true false false) (five false false false false false) (five false true false false false) (five false true true true false))
theorem reject59 (b : Problem r x y p q a diagram59) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 680 (b.joint (five true true false false false)))
       (b.mul 875 (b.joint (five true false true false false))))
       (b.mul 65 (b.joint (five false true true false false))))
       (b.mul 2095 (b.joint (five false false true true false))))
       (b.mul 3305 (b.joint (five true true true true false))))
       (b.mul 120 (b.partialCost (five true false false true true))))
       (b.mul 720 (b.joint (five true true true true true))))
       (b.mul 576 (b.positive b.gap)))
       (b.mul 6480 (b.positive (b.level 0))))
       (b.mul 5400 (b.positive (b.level 1))))
       (b.mul 10800 (b.positive (b.level 2))))
       (b.mul 7200 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 3,3,4,2,01
def diagram60 : Diagram :=
  (five (five false false false true false) (five false false false true false) (five false false false false true) (five false false true false false) (five true true false false false))
theorem reject60 (b : Problem r x y p q a diagram60) : False := by
  rcases b.merge (five true true false false false) with h0|h0
  · rcases b.merge (five false true false false true) with h1|h1
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 542850 (b.partialCost (five true false false false false)))
           (b.mul 2426580 (b.partialCost (five true true false false false))))
           (b.mul 1478705 (b.joint (five true false true true false))))
           (b.mul 776458 (b.joint (five true true true true false))))
           (b.mul 708766 (b.joint (five false false false false true))))
           (b.mul 695442 (b.joint (five true false false false true))))
           (b.mul 2140200 (b.partialCost (five true true false false true))))
           (b.mul 1878047 (b.joint (five false true true true true))))
           (b.mul 3934140 (b.positive (b.level 0))))
           (b.mul 5562690 (b.positive (b.level 1))))
           (b.mul 8547270 (b.positive (b.level 2))))
           (b.mul 9971610 (b.positive (b.level 3))))
           (b.mul 6399690 (b.positive (b.level 4))))
           (b.mul 809340 (b.negative b.gap)))
           (b.mul 2023350 h1))
      decide +kernel
    · rcases b.merge (five true false false false false) with h2|h2
      · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2685 (b.partialCost (five true true false false false)))
             (b.mul 1151 (b.joint (five false false true false false))))
             (b.mul 250 (b.joint (five false false true false true))))
             (b.mul 1710 (b.joint (five true true true true true))))
             (b.mul 3105 (b.positive (b.level 0))))
             (b.mul 2280 (b.positive (b.level 1))))
             (b.mul 5715 (b.positive (b.level 2))))
             (b.mul 5220 (b.positive (b.level 3))))
             (b.mul 3405 (b.positive (b.level 4))))
             (b.mul 330 (b.negative b.gap)))
             (b.mul 825 h1))
             (b.mul 825 h2))
        decide +kernel
      · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 9735 (b.partialCost (five false true false false false)))
             (b.mul 3592 (b.joint (five false true true true false))))
             (b.mul 1718 (b.joint (five false true false false true))))
             (b.mul 2427 (b.joint (five false false true false true))))
             (b.mul 8235 (b.joint (five true true true true true))))
             (b.mul 13005 (b.positive (b.level 0))))
             (b.mul 20085 (b.positive (b.level 1))))
             (b.mul 34710 (b.positive (b.level 2))))
             (b.mul 32280 (b.positive (b.level 3))))
             (b.mul 27420 (b.positive (b.level 4))))
             (b.mul 810 (b.negative b.gap)))
             (b.mul 2025 h0))
             (b.mul 36285 h2))
        decide +kernel
  · rcases b.merge (five true false false false false) with h1|h1
    · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 2058 (b.joint (five true false true true false)))
           (b.mul 3378 (b.joint (five true false false false true))))
           (b.mul 3960 (b.joint (five true false true false true))))
           (b.mul 1182 (b.joint (five true false true true true))))
           (b.mul 11238 (b.joint (five false true true true true))))
           (b.mul 2397 (b.joint (five true true true true true))))
           (b.mul 20600 (b.positive (b.level 0))))
           (b.mul 18180 (b.positive (b.level 1))))
           (b.mul 41420 (b.positive (b.level 2))))
           (b.mul 37460 (b.positive (b.level 3))))
           (b.mul 29540 (b.positive (b.level 4))))
           (b.mul 1320 (b.negative b.gap)))
           (b.mul 44580 h0))
           (b.mul 3300 h1))
      decide +kernel
    · rcases b.merge (five false true false false false) with h2|h2
      · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 1620 (b.joint (five false false true true false)))
             (b.mul 438 (b.joint (five false true true true false))))
             (b.mul 1098 (b.joint (five true false false false true))))
             (b.mul 6240 (b.joint (five false false true false true))))
             (b.mul 2280 (b.joint (five false false false true true))))
             (b.mul 12537 (b.joint (five true true true true true))))
             (b.mul 18180 (b.positive (b.level 0))))
             (b.mul 20600 (b.positive (b.level 1))))
             (b.mul 41420 (b.positive (b.level 2))))
             (b.mul 37460 (b.positive (b.level 3))))
             (b.mul 29540 (b.positive (b.level 4))))
             (b.mul 1320 (b.negative b.gap)))
             (b.mul 44580 h0))
             (b.mul 3300 h2))
        decide +kernel
      · rcases b.splitMerge (five true false false false false) (five false true false false false) with h3|h3|h3
        · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 111 (b.joint (five false false true true false)))
               (b.mul 551 (b.joint (five false true true false true))))
               (b.mul 221 (b.joint (five true false false true true))))
               (b.mul 214 (b.joint (five false false true true true))))
               (b.mul 330 (b.joint (five true false true true true))))
               (b.mul 379 (b.joint (five true true true true true))))
               (b.mul 1515 (b.positive (b.level 0))))
               (b.mul 1515 (b.positive (b.level 1))))
               (b.mul 3250 (b.positive (b.level 2))))
               (b.mul 2920 (b.positive (b.level 3))))
               (b.mul 2260 (b.positive (b.level 4))))
               (b.mul 110 (b.negative b.gap)))
               (b.mul 3715 h0))
               (b.mul 275 h3))
          decide +kernel
        · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 131 (b.joint (five false false true false false)))
               (b.mul 275 (b.joint (five true true false true false))))
               (b.mul 175 (b.joint (five false true true false true))))
               (b.mul 265 (b.joint (five true false true true true))))
               (b.mul 720 (b.positive (b.level 0))))
               (b.mul 600 (b.positive (b.level 1))))
               (b.mul 1320 (b.positive (b.level 2))))
               (b.mul 1320 (b.positive (b.level 3))))
               (b.mul 1320 (b.positive (b.level 4))))
               (b.mul 450 h2))
               (b.mul 600 h3))
          decide +kernel
        · apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 47 (b.joint (five true false false false false)))
               (b.mul 42 (b.joint (five false false false true false))))
               (b.mul 114 (b.joint (five true true false true false))))
               (b.mul 156 (b.joint (five false true true false true))))
               (b.mul 64 (b.joint (five true false true true true))))
               (b.mul 300 (b.positive (b.level 0))))
               (b.mul 360 (b.positive (b.level 1))))
               (b.mul 660 (b.positive (b.level 2))))
               (b.mul 660 (b.positive (b.level 3))))
               (b.mul 660 (b.positive (b.level 4))))
               (b.mul 225 h1))
               (b.mul 300 h3))
          decide +kernel

-- Successor lists 3,3,-,2,012
def diagram61 : Diagram :=
  (five (five false false false true false) (five false false false true false) (five false false false false false) (five false false true false false) (five true true true false false))
theorem reject61 (b : Problem r x y p q a diagram61) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 6 (b.joint (five true false false false false)))
       (b.mul 40 (b.partialCost (five true true false false false))))
       (b.mul 6 (b.joint (five false true true true false))))
       (b.mul 9 (b.joint (five true true true true false))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 3,3,-,2,0123
def diagram62 : Diagram :=
  (five (five false false false true false) (five false false false true false) (five false false false false false) (five false false true false false) (five true true true true false))
theorem reject62 (b : Problem r x y p q a diagram62) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 40 (b.partialCost (five true true false false false)))
       (b.mul 6 (b.joint (five true false true false false))))
       (b.mul 6 (b.joint (five false true false true false))))
       (b.mul 9 (b.joint (five true true true true false))))
       (b.mul 20 (b.positive (b.level 0))))
       (b.mul 20 (b.positive (b.level 1))))
       (b.mul 80 (b.positive (b.level 2))))
       (b.mul 20 (b.positive (b.level 3))))
  decide +kernel

-- Successor lists 3,4,-,12,02
def diagram63 : Diagram :=
  (five (five false false false true false) (five false false false false true) (five false false false false false) (five false true true false false) (five true false true false false))
theorem reject63 (b : Problem r x y p q a diagram63) : False := by
  apply b.impossible (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.combine (b.mul 480 (b.sink 2))
       (b.mul 34 (b.joint (five true false true false false))))
       (b.mul 580 (b.joint (five true true true false false))))
       (b.mul 40 (b.joint (five true false false true false))))
       (b.mul 40 (b.joint (five true false true false true))))
       (b.mul 114 (b.joint (five false true false true true))))
       (b.mul 301 (b.joint (five true true true true true))))
       (b.mul 136 (b.positive b.gap)))
       (b.mul 1100 (b.positive (b.level 0))))
       (b.mul 1100 (b.positive (b.level 1))))
       (b.mul 1400 (b.positive (b.level 2))))
       (b.mul 380 (b.positive (b.level 3))))
       (b.mul 380 (b.positive (b.level 4))))
  decide +kernel


end Triangle.Strict.Five
