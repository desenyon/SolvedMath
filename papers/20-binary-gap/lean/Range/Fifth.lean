module
public import Range.Truncate
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace BinaryRange
open Finset
set_option maxHeartbeats 1000000 in
theorem fifth (x : ℕ) :
    fac (x+5) ≤ 30 * truncation 5 (2*(x+5)) (x+5) := by
  have pos := fac_pos x
  have c1 : (1:ℤ)*((2*(x+5)-1).choose 1:ℤ)=(2*(x:ℤ)+9) := by
    simp [Nat.cast_sub (by omega : 1 ≤ 2*(x+5))]; ring
  have c2 : (2:ℤ)*((2*(x+5)-2).choose 2:ℤ)=(2*(x:ℤ)+8)*(2*(x:ℤ)+7) := by
    have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) (Nat.descFactorial_eq_factorial_mul_choose (2*(x+5)-2) 2).symm
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 2 ≤ 2*(x+5))] at e
    simp only [show 2*(x+5)-2=2*x+8 by omega] at e ⊢
    push_cast at e
    linear_combination e
  have c3 : (6:ℤ)*((2*(x+5)-3).choose 3:ℤ)=(2*(x:ℤ)+7)*(2*(x:ℤ)+6)*(2*(x:ℤ)+5) := by
    have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) (Nat.descFactorial_eq_factorial_mul_choose (2*(x+5)-3) 3).symm
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 3 ≤ 2*(x+5))] at e
    simp only [show 2*(x+5)-3=2*x+7 by omega] at e ⊢
    push_cast at e
    linear_combination e
  have c4 : (24:ℤ)*((2*(x+5)-4).choose 4:ℤ)=(2*(x:ℤ)+6)*(2*(x:ℤ)+5)*(2*(x:ℤ)+4)*(2*(x:ℤ)+3) := by
    have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) (Nat.descFactorial_eq_factorial_mul_choose (2*(x+5)-4) 4).symm
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 4 ≤ 2*(x+5))] at e
    simp only [show 2*(x+5)-4=2*x+6 by omega] at e ⊢
    push_cast at e
    linear_combination e
  have c5 : (120:ℤ)*((2*(x+5)-5).choose 5:ℤ)=(2*(x:ℤ)+5)*(2*(x:ℤ)+4)*(2*(x:ℤ)+3)*(2*(x:ℤ)+2)*(2*(x:ℤ)+1) := by
    have e := congrArg Nat.cast (α:=ℕ) (β:=ℤ) (Nat.descFactorial_eq_factorial_mul_choose (2*(x+5)-5) 5).symm
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 5 ≤ 2*(x+5))] at e
    simp only [show 2*(x+5)-5=2*x+5 by omega] at e ⊢
    push_cast at e
    linear_combination e
  have ident : 120*truncation 5 (2*(x+5)) (x+5) - 4*fac (x+5) =
      (4*(x:ℤ)^5+140*(x:ℤ)^4+960*(x:ℤ)^3+2680*(x:ℤ)^2+3296*(x:ℤ)+1440)*fac x := by
    simp only [truncation,sum_range_succ,sum_range_zero,term,Nat.choose_zero_right,
      Nat.add_sub_cancel,Nat.sub_zero,show x+5-1=x+4 by omega,show x+5-2=x+3 by omega,show x+5-3=x+2 by omega,show x+5-4=x+1 by omega]
    simp only [fac,Nat.factorial_succ]
    push_cast
    linear_combination
      (-120*((x:ℤ)+1)*((x:ℤ)+2)*((x:ℤ)+3)*((x:ℤ)+4)*(x.factorial:ℤ))*c1 +
      (60*((x:ℤ)+1)*((x:ℤ)+2)*((x:ℤ)+3)*(x.factorial:ℤ))*c2 +
      (-20*((x:ℤ)+1)*((x:ℤ)+2)*(x.factorial:ℤ))*c3 +
      (5*((x:ℤ)+1)*(x.factorial:ℤ))*c4 +
      (-1*(x.factorial:ℤ))*c5
  have hn : 0 ≤ 120*truncation 5 (2*(x+5)) (x+5) - 4*fac (x+5) := by
    rw [ident]
    positivity
  omega
end BinaryRange
