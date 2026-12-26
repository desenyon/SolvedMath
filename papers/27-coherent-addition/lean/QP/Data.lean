module
public import QP.Block
public import QP.Arithmetic
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace QP
open Matrix Finset
open scoped ComplexOrder

def J4 : Z 4 4 :=
  !![ 0,  0, -1,  0;
      0,  0,  0, -1;
      1,  0,  0,  0;
      0,  1,  0,  0]

theorem j4_ok : J4ᵀ = -J4 ∧ J4ᵀ * J4 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

end QP
