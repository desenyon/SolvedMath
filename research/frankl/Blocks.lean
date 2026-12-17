import Restriction

/-! A finite obstruction to choosing a common law after a
prescribed deletion. Only the six-coordinate blocks are enumerated. -/
open Finset
namespace Frankl.Obstacle

def red : Finset (Finset (Fin 6)) := {∅,{0,1,2}}
def blue : Finset (Finset (Fin 6)) :=
  {{3,4},
   {0,3,4},
   {1,3,4},
   {0,1,3,4},
   {0,1,2,3,4},
   {3,5},
   {0,3,5},
   {2,3,5},
   {0,2,3,5},
   {0,1,2,3,5},
   {4,5},
   {1,4,5},
   {2,4,5},
   {1,2,4,5},
   {0,1,2,4,5},
   {3,4,5},
   {0,3,4,5},
   {1,3,4,5},
   {0,1,3,4,5},
   {2,3,4,5},
   {0,2,3,4,5},
   {1,2,3,4,5},
   {0,1,2,3,4,5}}
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem base :
    red.card = 2 ∧ blue.card = 23 ∧ ∅ ∈ red ∧ univ ∈ blue ∧
    (∀ A ∈ blue, A ∉ red) ∧
    (∀ A ∈ red, ∀ B ∈ red, A ∪ B ∈ red) ∧
    (∀ A ∈ red, ∀ B ∈ blue, A ∪ B ∈ blue) ∧
    (∀ y : Fin 6,
      ((∑ s ∈ red, sign y s) = 0 ∧ (∑ s ∈ blue, sign y s) = -1) ∨
      ((∑ s ∈ red, sign y s) = -2 ∧ (∑ s ∈ blue, sign y s) = 13)) := by
  decide +kernel

theorem blue_closed : ∀ A ∈ blue, ∀ B ∈ blue, A ∪ B ∈ blue := by
  decide +kernel
end Frankl.Obstacle
