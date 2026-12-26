module
public import QP.Block
public import QP.Value
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace QP
open Matrix Finset
open scoped ComplexOrder

def J6 : Z 6 6 :=
  !![ 0,  0,  0, -1,  0,  0;
      0,  0,  0,  0, -1,  0;
      0,  0,  0,  0,  0, -1;
      1,  0,  0,  0,  0,  0;
      0,  1,  0,  0,  0,  0;
      0,  0,  1,  0,  0,  0]

def J4 : Z 4 4 :=
  !![ 0,  0, -1,  0;
      0,  0,  0, -1;
      1,  0,  0,  0;
      0,  1,  0,  0]

def S4 : Z 4 6 :=
  !![ 0,  1,  0,  0,  0,  0;
      0,  0,  1,  0,  0,  0;
      0,  0,  0,  0,  1,  0;
      0,  0,  0,  0,  0,  1]

def P6 : Z 6 6 :=
  !![ 1,  0,  0,  0,  0,  0;
      0,  1,  0,  0,  0,  0;
      0,  0,  1,  0,  0,  0;
      0,  0,  0,  0,  1,  0;
      0,  0,  0,  0,  0,  1;
      0,  0,  0,  0,  0,  0]

def P4 : Z 6 4 :=
  !![ 0,  0,  0,  0;
      1,  0,  0,  0;
      0,  1,  0,  0;
      0,  0,  1,  0;
      0,  0,  0,  1;
      0,  0,  0,  0]

def K : Z 6 6 :=
  !![ 0,  0,  0,  0,  0,  0;
      0,  0,  1,  0,  0,  0;
      0, -1,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1;
      0,  0,  0,  0,  1,  0;
      2,  0,  0,  0,  0,  0]

def L : Z 6 6 :=
  !![ 0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  1;
      0,  0,  0,  0, -1,  0;
      0,  0,  1,  0,  0,  0;
      0, -1,  0,  0,  0,  0;
      0,  0,  0,  2,  0,  0]

def literal : Tensor ℤ 6 := fun a b i j =>
  blockZ P6 J6 1 a b i j + blockZ P4 J4 S4 a b i j +
    K i a * K j b + L i b * L j a

theorem j6_ok : J6ᵀ = -J6 ∧ J6ᵀ * J6 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem j4_ok : J4ᵀ = -J4 ∧ J4ᵀ * J4 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem numbers_eq : ∀ a b i j : Fin 6, literal a b i j = numbers a b i j := by
  decide +kernel

def wt (i : Fin 6) : ℤ := if i = 0 then 2 else 1
theorem rows : ∀ i j : Fin 6,
    wt i * ∑ a, numbers a a i j = if i = j then 8 else 0 := by decide +kernel
theorem cols : ∀ a b : Fin 6,
    ∑ i, wt i * numbers a b i i = if a = b then 8 else 0 := by decide +kernel
end QP
