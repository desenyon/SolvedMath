module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
abbrev F := ZMod 2
abbrev V (I : Type) := I → F
abbrev M (I J : Type) := Matrix I J F

theorem two (x : F) : x=0 ∨ x=1 := by revert x; decide
theorem twice (x : F) : x+x=0 := by revert x; decide
theorem sizeF : Fintype.card F = 2 := ZMod.card _
theorem sizeV (I : Type) [DecidableEq I] [Fintype I] : Fintype.card (V I) = 2^Fintype.card I := by
  rw [Fintype.card_fun,sizeF]
