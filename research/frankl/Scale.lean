import Columns

/-! For any prescribed positive coefficient, make the largest
ordinary score small compared to the magnitude of a negative red score. -/
namespace Frankl.Palette
noncomputable section

def redValue (d n : ℕ) : ℝ :=
  (1-(2:ℝ)^d)*((2:ℝ)^d+1)^(n+1) + ((2:ℝ)^d)^(n+2)
def otherValue (d n : ℕ) : ℝ := ((2:ℝ)^d+1)^(n+1) - 2

theorem bury (s : ℝ) (h : 1 ≤ s) : ∃ n : ℕ, s^(n+2) ≤ (s+1)^(n+1) := by
  have pos : 0 < s := lt_of_lt_of_le zero_lt_one h
  obtain ⟨n,m⟩ := exists_nat_gt (s*s)
  refine ⟨n,?_⟩
  have t : s ≤ (1 + 1/s)^(n+1) := by
    have a : 0 < 1 / s := one_div_pos.mpr pos
    have u : s ≤ (↑(n+1 : ℕ):ℝ) * (1/s) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ pos]
      push_cast
      linarith only [m]
    exact (le_trans u (le_add_of_nonneg_left zero_le_one)).trans
      (one_add_mul_le_pow (by linarith only [a]) _)
  have b := mul_le_mul_of_nonneg_right t (pow_nonneg pos.le (n+1))
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ pos.ne',mul_comm s] at b
  rw [pow_succ _ (n+1)]
  exact b

theorem dimensions (t : ℝ) (ht : 0 < t) : ∃ d n : ℕ, 0 < d ∧
    redValue d n < 0 ∧ 0 < otherValue d n ∧
    t * redValue d n + (1-t) * otherValue d n < 0 := by
  obtain ⟨d,m⟩ := exists_nat_gt (2 + 1/t)
  have a : 0 < 1/t := one_div_pos.mpr ht
  have hd : 0 < d := by exact_mod_cast (by linarith only [m,a] : 0 < (d:ℝ))
  let s := (2:ℝ)^d
  have k : (d:ℝ) < s := by unfold s;exact_mod_cast (Nat.lt_two_pow_self (n := d))
  have h : 2 + 1/t < s := m.trans k
  obtain ⟨n,b⟩ := bury s (by linarith only [h,a])
  let v := (s+1)^(n+1)
  have big : 2 < v := by
    have l : 1 ≤ s + 1 := by linarith only [h,a]
    have w : s + 1 ≤ v := by
      change s + 1 ≤ (s+1)^(n+1)
      rw [pow_succ]
      exact le_mul_of_one_le_left (zero_le_one.trans l) (one_le_pow₀ l)
    linarith only [w,h,a]
  have vp : 0 < v := by linarith only [big]
  have br : redValue d n ≤ (2-s)*v := by
    change (1-s)*v+s^(n+2) ≤ (2-s)*v
    change s^(n+2) ≤ v at b
    linarith only [b]
  have bo : otherValue d n = v-2 := rfl
  have c : 1 < (s-2)*t := (div_lt_iff₀ ht).mp (by linarith only [h])
  have neg := mul_neg_of_neg_of_pos (by linarith only [h,a] : 2-s < 0) vp
  refine ⟨d,n,hd,br.trans_lt neg,by rw [bo];exact sub_pos.mpr big,?_⟩
  have tv := mul_pos ht (show 0 < otherValue d n from bo.symm ▸ sub_pos.mpr big)
  linarith only [mul_le_mul_of_nonneg_left br ht.le,mul_lt_mul_of_pos_right c vp,bo,tv]
end
end Frankl.Palette
