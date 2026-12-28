module
public import N.Test

@[expose] public section
namespace Block

theorem beats (r : ℕ) : 8*(r+16) < 2^(r+8) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.succ_add,pow_succ]
    omega

theorem save (t : ℕ) : 2^t * 15^(16*t) ≤ 2^(4*(16*t)) := by
  rw [←mul_assoc,pow_mul,pow_mul (2 : ℕ),←mul_pow]
  exact Nat.pow_le_pow_left (by decide) t

theorem overhead {n k t r : ℕ} (ht : t = 2^(r+8)) (hk : k = 16*t) (hn : n = 4*k) :
    (2*n)^(2*n) * 2^(2*n) * 15^(k*k) < 2^(4*(k*k)) := by
  have x : 2*n = 2^(r+15) := by
    rw [show r+15 = r+8+7 by omega,pow_add,←ht]
    omega
  have z := beats r
  have p : 8*(r+16) < t := by omega
  have kp : 0 < k := by omega
  have q : (r+15)*(2*n)+2*n < t*k := by
    have y := Nat.mul_lt_mul_of_pos_right p kp
    rw [show 2*n = 8*k by omega]
    nlinarith
  have w : k*k = 16*(t*k) := by rw [←mul_assoc,←hk]
  calc
    _ = 2^((r+15)*(2*n)+2*n) * 15^(k*k) := by
      rw [pow_add,pow_mul (2 : ℕ) (r+15),←x]
    _ < 2^(t*k) * 15^(k*k) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      exact Nat.pow_lt_pow_right (by decide) q
    _ ≤ _ := by rw [w]; exact save _

theorem small {n k t r : ℕ} (ht : t = 2^(r+8)) (hk : k = 16*t) (hn : n = 4*k) :
    (2*n)^(2*n) * (2^(n*n) * (2^(n*n-k*k*(2*2)) * (2^(2*2)-1)^(k*k))) <
    2^((n-1)*n) * 2^((n-1)*n) := by
  have m := overhead ht hk hn
  have sz : k*k*4 ≤ n*n := by rw [hn]; nlinarith
  have s : 4*(k*k) + (n*n-k*k*4) = n*n := by omega
  have w : (n-1)*n + n = n*n := by
    have a : 0 < n := by rw [hn,hk,ht]; positivity
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left n a)]
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(2*n))
  change (2*n)^(2*n) * (2^(n*n) * (2^(n*n-k*k*4) * 15^(k*k))) * _ < _
  calc
    _ = ((2*n)^(2*n) * 2^(2*n) * 15^(k*k)) * (2^(n*n-k*k*4) * 2^(n*n)) := by ac_rfl
    _ < 2^(4*(k*k)) * (2^(n*n-k*k*4) * 2^(n*n)) :=
      Nat.mul_lt_mul_of_pos_right m (by positivity)
    _ = _ := by
      rw [←mul_assoc,←pow_add,s,←pow_add,←pow_add,←pow_add]
      congr 1
      omega
