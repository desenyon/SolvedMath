module
public import D.Val
public import D.Leading

@[expose] public section
noncomputable section
namespace Dyadic
open Finset

def logN (n : ℕ) := Nat.log 2 (n+1)
def h (n : ℕ) := n-logN n
def d (n : ℕ) := n+1-2^logN n
def base (n : ℕ) : ℤ := if n+2 = 2^(logN n+1) then 1 else 0

theorem levels (n : ℕ) :
    logN n ≤ n ∧ 2^logN n ≤ n+1 ∧ n+1 < 2^logN n*2 := by
  unfold logN
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  rw [pow_succ] at u
  exact ⟨Nat.le_of_lt_succ (Nat.log_lt_self _ (by omega)),Nat.pow_log_le_self _ (by omega),u⟩

theorem half (n : ℕ) : 2*d n ≤ n := by
  unfold d
  have := levels n
  omega

variable {n i : ℕ}

theorem level_val (hi : i ≤ n) :
    h n ≤ val (n-i)+i ∧
    (i=d n → h n = val (n-i)+i) ∧
    (d n < i → h n < val (n-i)+i) ∧
    ((n+1-i)%2=1 → (h n = val (n-i)+i ↔ i=0 ∧ n+2=2^(logN n+1))) := by
  have hn := levels n
  let z := 2^(logN n+1)-(n-i+1)
  have hz : z = 2^logN n*2-(n-i+1) := by unfold z; rw [pow_succ]
  have a := complement (logN n+1) (n-i) z (by rw [pow_succ]; omega)
  have b := strict_val z (by omega)
  unfold d h
  rw [pow_succ]
  refine ⟨by omega,?_,?_,?_⟩
  · intro e
    have hz' : z = 2^logN n := by omega
    rw [hz'] at a
    have := val_power (logN n)
    omega
  · intro e
    have u := val_above (logN n) (z-2^logN n) (by omega) (by omega)
    rw [Nat.add_sub_of_le (show 2^logN n ≤ z by omega)] at u
    omega
  · intro he
    by_cases g : z=1
    · omega
    have u := strict_val (z/2) (by omega)
    rw [val_step z] at a
    omega

def rem (l : ℕ) : ℕ := l.factorial / 2^val l
def coef (n i : ℕ) : ℤ := (-1)^i * (rem (n-i) : ℤ) * 2^(val (n-i) + i - h n)
def bit (n i : ℕ) : F := (coef n i : F)

theorem rem_fact (l : ℕ) : 2^val l * rem l = l.factorial :=
  Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=2) (n:=l.factorial))

theorem rem_odd (l : ℕ) : (rem l : F) = 1 := by
  apply (two _).resolve_left
  intro e
  have g := (ZMod.natCast_eq_zero_iff _ 2).mp e
  apply pow_succ_padicValNat_not_dvd (p:=2) (Nat.factorial_ne_zero l)
  change 2^(val l+1) ∣ _
  rw [pow_succ]
  exact (mul_dvd_mul_left (2^val l) g).trans (dvd_of_eq (rem_fact l))

theorem coef_factor (hi : i ≤ n) :
    (2:ℤ)^h n * coef n i = (-2)^i * (n-i).factorial := by
  have a : (2:ℤ)^val (n-i) * rem (n-i) = (n-i).factorial := by exact_mod_cast rem_fact (n-i)
  have e : (2:ℤ)^h n * 2^(val (n-i)+i-h n) = 2^val (n-i) * 2^i := by
    rw [← pow_add,Nat.add_sub_of_le (level_val hi).1,pow_add]
  unfold coef
  rw [← a, show (-2:ℤ) = (-1)*2 by decide,mul_pow]
  linear_combination (-1:ℤ)^i * (rem (n-i) : ℤ) * e

theorem bit_iff (hi : i ≤ n) : bit n i = 1 ↔ h n = val (n-i)+i := by
  have he : (-1:F) = 1 := by decide
  have hz : (2:F) = 0 := by decide
  unfold bit coef
  push_cast
  rw [he,one_pow,rem_odd,_root_.one_mul,_root_.one_mul,hz]
  have := (level_val hi).1
  by_cases g : h n = val (n-i)+i
  · simp [g]
  rw [zero_pow (by omega : val (n-i)+i-h n ≠ 0)]
  simp [g]

theorem bit_lead (n : ℕ) : Leading n (d n) (bit n) := by
  have hd := half n
  have e : d n ≤ n := by omega
  refine ⟨e,(bit_iff e).mpr ((level_val e).2.1 rfl),?_⟩
  intro j hj h
  exact (two _).resolve_right fun a => ((level_val h).2.2.1 hj).ne ((bit_iff h).mp a)

theorem base_bit (hi : i ≤ n) :
    ((n+1-i : ℕ) : F) * bit n i = if i=0 then (base n : F) else 0 := by
  have u := (level_val hi).2.2.2
  have hz : ((n+1-i : ℕ) : F) = 0 ↔ (n+1-i)%2=0 := by
    rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  unfold base
  have e : n+2=2^(logN n+1) → (n+1)%2=1 := by rw [pow_succ]; omega
  rcases two ((n+1-i:ℕ) : F) with a|a
  · have := hz.mp a
    rw [a,zero_mul]
    split_ifs <;> simp; omega
  have v : (n+1-i)%2=1 := by
    have : (n+1-i)%2 ≠ 0 := fun h => one_ne_zero (a.symm.trans (hz.mpr h))
    omega
  rw [a,_root_.one_mul]
  have eq := (bit_iff hi).trans (u v)
  rcases two (bit n i) with y|y
  · have f := mt eq.mpr (by rw [y]; decide : bit n i ≠ 1)
    rw [y]
    split_ifs <;> simp; tauto
  obtain ⟨rfl,t⟩ := eq.mp y
  simp [t,y]
