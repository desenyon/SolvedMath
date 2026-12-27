module
public import L.Digits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Lag.Pack
open Finset

def unitRow : ℕ := digits (fun _ => 1)
def pad (K : ℕ) := K * unitRow
def up (K : ℕ) (x : ℤ) : ℕ := (K+x).toNat
def chart (K : ℕ) (f : ℕ → ℤ) : ℕ := digits (fun i => up K (f i))
def mass (f : ℕ → ℤ) := ∑ i ∈ range width, (f i).natAbs
def flag (K x : ℕ) := x - (x &&& pad (K-1))
def abspack (K x : ℕ) :=
  let y := flag K x
  2*(x &&& (y-y/K)) + pad K - x
def weight (K x : ℕ) := abspack K x % (base - 1)

theorem pad_eq (K : ℕ) : pad K = digits (fun _ => K) := by
  simp [pad,unitRow,digits_scale]

theorem digit_bound {f : ℕ → ℤ} {i : ℕ} (hi : i < width) : (f i).natAbs ≤ mass f := by
  exact single_le_sum (f:=fun j => (f j).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

variable {K : ℕ} {f : ℕ → ℤ} (he : ∃ n : ℕ, K = 2^n) (hK : 2*K < base) (hf : mass f < K)

include hf hK in
theorem up_bound (i : ℕ) (hi : i < width) : up K (f i) < base := by
  have := digit_bound (f:=f) hi
  unfold up
  omega

include he in
theorem low_mod (a : ℕ) : (a &&& (K-1)) = a % K := by
  obtain ⟨n,rfl⟩ := he
  exact Nat.and_two_pow_sub_one_eq_mod _ _

def sign (x : ℤ) : ℕ := if x < 0 then 0 else 1

theorem low_flag (x : ℤ) (h : x.natAbs < K) :
    up K x - up K x % K = K * sign x := by
  unfold up sign
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have e : ((K : ℤ)+x).toNat = x.toNat + K * 1 := by omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    omega

include he hf hK in
theorem flag_eq : flag K (chart K f) = K * digits (fun i => sign (f i)) := by
  rw [flag,chart,pad_eq,digits_and (up_bound hK hf) (fun _ _ => by omega)]
  simp_rw [low_mod he]
  rw [digits_sub (fun _ _ => Nat.mod_le _ _),digits_scale]
  exact digits_congr fun i hi => low_flag _ ((digit_bound hi).trans_lt hf)

include he hf hK in
theorem extract_pos :
    (chart K f &&& (flag K (chart K f) - flag K (chart K f)/K)) =
      digits (fun i => (f i).toNat) := by
  have hk : 0 < K := by omega
  rw [flag_eq he hK hf,Nat.mul_div_cancel_left _ hk,digits_scale,
    digits_sub (by intro i _; exact Nat.le_mul_of_pos_left _ hk),chart,
    digits_and (up_bound hK hf) (by
      intro i _
      unfold sign
      split <;> simp <;> omega)]
  apply digits_congr
  intro i hi
  have hm := (digit_bound (f:=f) hi).trans_lt hf
  dsimp [sign]
  split
  · simp;omega
  · rw [mul_one,low_mod he]
    have e : up K (f i) = (f i).toNat + K*1 := by unfold up;omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

include he hf hK in
theorem abs_eq :
    abspack K (chart K f) = digits (fun i => (f i).natAbs) := by
  simp only [abspack,extract_pos he hK hf]
  rw [digits_scale,pad_eq,digits_add,chart,digits_sub (by intro i _;unfold up;omega)]
  apply digits_congr
  intro i hi
  have hm := (digit_bound (f:=f) hi).trans_lt hf
  unfold up
  omega

include he hf hK in
theorem weight_eq : weight K (chart K f) = mass f := by
  rw [weight,abs_eq he hK hf]
  exact digits_mod _ (show mass f < base-1 by omega)

end Lag.Pack
