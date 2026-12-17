import RangeLaw

/-! Exact range of shares valid simultaneously across all block counts
at fixed positive block width d. Above the threshold, every sufficiently
large block count is an obstruction even for the unit test. -/
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ} {t : ℝ}

theorem grow {s ε : ℝ} (p : 0 < s) (e : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, s^(n+2) < ε*(s+1)^(n+1) := by
  obtain ⟨N,h⟩ := exists_nat_gt (s*s/ε)
  refine ⟨N,fun n k => ?_⟩
  have v : s*s < (↑(n+1 : ℕ):ℝ)*ε := (div_lt_iff₀ e).mp
    (h.trans_le (by exact_mod_cast Nat.le_succ_of_le k))
  have b : s < ε*(1+1/s)^(n+1) := by
    have z : 0 < 1/s := one_div_pos.mpr p
    have a : s < ε*((↑(n+1 : ℕ):ℝ) * (1/s)) := by
      rw [← mul_assoc,← mul_div_assoc,mul_one,lt_div_iff₀ p,mul_comm ε]
      exact v
    exact a.trans_le (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith only [z]) _))
      e.le)
  have c := mul_lt_mul_of_pos_right b (pow_pos p (n+1))
  rw [mul_assoc,← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ p.ne',mul_comm s] at c
  rw [pow_succ _ (n+1)]
  exact c

theorem above (hd : 0 < d) (ht : t ≤ 1) (h : 1/(2:ℝ)^d < t) :
    ∃ N : ℕ, ∀ n ≥ N, Counter d n t := by
  let s := (2:ℝ)^d
  have p : 0 < s := by unfold s;positivity
  have e : 0 < t*s-1 := sub_pos.mpr ((div_lt_iff₀ p).mp h)
  obtain ⟨N,m⟩ := grow p e
  refine ⟨N,fun n k => ?_⟩
  have a := mul_le_of_le_one_left (pow_pos p (n+2)).le ht
  have neg : t * redValue d n + (1-t) * otherValue d n < 0 := by
    change t*((1-s)*(s+1)^(n+1)+s^(n+2)) + (1-t)*((s+1)^(n+1)-2) < 0
    linarith only [a,m n k,ht]
  have big : 1 < s := one_lt_pow₀ (by norm_num) hd.ne'
  have z : 0 < otherValue d n := by
    change 0 < (s+1)^(n+1)-2
    rw [pow_succ]
    have f := le_mul_of_one_le_left (show 0 ≤ s+1 by positivity)
      (show 1 ≤ (s+1)^n from one_le_pow₀ (by linarith only [big]))
    linarith only [f,big]
  apply obstruction d n hd ht _ neg
  by_contra! u
  have tp : 0 < t := (one_div_pos.mpr p).trans h
  linarith only [mul_lt_mul_of_pos_left u tp,z,neg]

theorem sharp (hd : 0 < d) (a : 0 ≤ t) (b : t ≤ 1) :
    (∀ n, Works d n t) ↔ t ≤ 1/(2:ℝ)^d := by
  constructor
  · intro k
    by_contra! g
    obtain ⟨N,h⟩ := above hd b g
    exact (h N le_rfl).fails (k N)
  exact fun g n => below ⟨0,hd⟩ n a g
end
end Frankl.Palette
