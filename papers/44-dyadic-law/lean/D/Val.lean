module
public import D.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section
noncomputable section
namespace Dyadic

def val (n : ℕ) := padicValNat 2 n.factorial

theorem val_step (n : ℕ) : val n = val (n/2) + n/2 := by
  let j := n/2
  have h : n=2*j+n%2 := by unfold j; omega
  change val n = val j + j
  rw [h]
  unfold val
  rw [padicValNat_factorial_mul_add j (by omega),padicValNat_factorial_mul]

theorem complement (k n x : ℕ) (h : n+x+1=2^k) :
    val n + val x + k = n+x := by
  induction k generalizing n x with
  | zero =>
    rw [pow_zero] at h
    have hn : n=0 := by omega
    have hx : x=0 := by omega
    simp [hn,hx,val]
  | succ k ih =>
    rw [pow_succ] at h
    have := ih (n/2) (x/2) (by omega)
    rw [val_step n,val_step x]
    omega

theorem strict_val (n : ℕ) (h : 0<n) : val n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [val_step n]
    by_cases hx : 0 < n/2
    · have := ih _ (by omega : n/2<n) hx
      omega
    rw [show n/2 = 0 by omega]
    simpa [val]

theorem val_power (a : ℕ) : val (2^a)+1=2^a := by
  induction a with
  | zero => simp [val]
  | succ a ih =>
    rw [pow_succ,val_step, Nat.mul_div_cancel _ (by decide : 0<2)]
    omega

theorem val_above (a i : ℕ) (hi : 0 < i) (hl : i<2^a) :
    val (2^a+i)+2 ≤ 2^a+i := by
  induction a generalizing i with
  | zero => rw [pow_zero] at hl; omega
  | succ a ih =>
    rw [pow_succ] at hl ⊢
    rw [val_step,show (2^a*2+i)/2 = 2^a+i/2 by omega]
    by_cases he : 0 < i/2
    · have := ih (i/2) he (by omega)
      omega
    have := val_power a
    simp only [show i/2=0 by omega,Nat.add_zero]
    omega

