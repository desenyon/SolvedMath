module
public import Higher.Construction

@[expose] public section
namespace Higher
variable {n d D k : ℕ}

theorem box (q d : ℕ) (hq : 0 < q) : q^d ≤ (q*d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Nat.choose_mul_right (Nat.succ_ne_zero d),Nat.succ_sub_one]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose d (by rw [Nat.mul_succ];omega)))

theorem sized (hd : 0 < d) (hD : 0 < D) (hn : 12*d*D*k ≤ n) (hk : 3*D ≤ k^d) :
    Hard n d D (k^d) := by
  have hk0 : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow hd.ne'] at hk
    omega
  have h1 : 3*D ≤ 3*d*D*k := by
    calc
      _ ≤ 3*D*(d*k) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have h2 : d ≤ 3*d*D*k := by
    calc
      _ ≤ d*(3*D*k) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hs : 3*D*(2*k*d+1)+d ≤ n := by
    rw [show 3*D*(2*k*d+1)+d = 2*(3*d*D*k)+3*D+d by ring]
    rw [show 12*d*D*k = 4*(3*d*D*k) by ring] at hn
    omega
  apply (construction hd hD hs).weaken
  have he := box (2*k) d (by positivity)
  rw [mul_pow] at he
  have h3 := Nat.mul_le_mul_right (k^d) (Nat.le_self_pow hd.ne' 2)
  omega

/-- Degree d at the source, arbitrary larger allowed representing degree D. -/
theorem tradeoff (hd : 0 < d) (hD : d ≤ D) (hn : 36*d*D^2 ≤ n) :
    Hard n d D ((n/(12*d*D))^d) := by
  have hpos := hd.trans_le hD
  apply sized hd hpos
  · rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  apply le_trans _ (Nat.le_self_pow hd.ne' _)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [show 3*D*(12*d*D) = 36*d*D^2 by ring]
  exact hn

/-- A linear exact threshold with a designated large linear weight. -/
theorem linear (hD : 0 < D) (hn : 36*D^2 ≤ n) :
    Hard n 1 D (n/(12*D)) := by
  simpa using tradeoff (n:=n) (d:=1) (by decide) hD (by simpa)

theorem uniform (hd : 0 < d) (hD : d ≤ D) (hn : 36*D^3 ≤ n) :
    Hard n d D ((n/(12*D^2))^d) := by
  have hpos := hd.trans_le hD
  have h : 36*d*D^2 ≤ n := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hD)) ?_
    rwa [show 36*D*D^2 = 36*D^3 by ring]
  apply (tradeoff hd hD h).weaken
  apply Nat.pow_le_pow_left
  apply Nat.div_le_div_left _ (by positivity)
  rw [show 12*D^2 = 12*D*D by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)

end Higher
