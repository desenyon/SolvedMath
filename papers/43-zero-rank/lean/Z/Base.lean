module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Matrix Finset
noncomputable section
namespace Vanish

abbrev Mat (I : Type) := Matrix I I ℚ
def Sign {I : Type} (A : Mat I) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1
def Possible (n r : ℕ) : Prop := ∃ A : Mat (Fin n), Sign A ∧ A.permanent = 0 ∧ A.rank = r
