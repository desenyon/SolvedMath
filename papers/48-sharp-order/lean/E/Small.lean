module
public import E.UnionBound

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

theorem beta_decay (odd : (2:F) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, beta F (n+1) n ≤ (1/2:ℝ)^n := by
  have h : 1/size F < (2/5:ℝ) := by
    rw [div_lt_iff₀ (size_pos F)]
    linarith [size_three odd]
  obtain ⟨C,_,hc⟩ := exp_bound odd h
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul (C*(2/5))
  rw [mul_zero] at g
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hc,
    g.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n h₁ h₂
  simp only [Nat.add_sub_cancel,pow_succ] at h₁
  have u := mul_le_mul_of_nonneg_right h₂.le (by positivity : (0:ℝ)≤(1/2:ℝ)^n)
  rw [mul_assoc,← mul_pow,show (4/5:ℝ)*(1/2)=2/5 by norm_num,one_mul] at u
  exact h₁.trans (by linarith)

theorem light_decay (odd : (2:F) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (baseS^2)^(n+2)*(baseS^2)^(n+1) *
      (beta F (n+1) n + Real.sqrt (squareCost F n)) ≤ 1 := by
  let a := baseS ^ 2
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a*a*(3/4) by unfold a;positivity)
    (by unfold a baseS;norm_num)).const_mul (a^3*3)
  rw [mul_zero] at e
  filter_upwards [beta_decay odd,e.eventually_lt_const (zero_lt_one)] with n hn g
  have u : 1/size F ^ n ≤ (1/2:ℝ)^n := by
    conv => lhs; rw [← one_pow n (M:=ℝ),← div_pow]
    exact pow_le_pow_left₀ (by have := size_pos F; positivity)
      (one_div_le_one_div_of_le (by norm_num) (size_ge F)) _
  have p : (1/2:ℝ)^n ≤ ((3/4:ℝ)^2)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have q : Real.sqrt (squareCost F n) ≤ 2*(3/4:ℝ)^n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    unfold squareCost
    linarith [pow_nonneg (show (0:ℝ)≤1/2 by norm_num) n]
  have y := hn.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ)≤3/4) n)
  apply le_trans _ g.le
  rw [mul_pow,mul_pow,pow_add,pow_succ]
  have t : beta F (n+1) n + Real.sqrt (squareCost F n) ≤ 3*(3/4:ℝ)^n := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left t (by unfold baseS;positivity))
  unfold a
  exact le_of_eq (by ring)

theorem weak_small (odd : (2:F) ≠ 0) {δ : ℝ} (s : SmallWeight F δ) :
    ∀ᶠ n : ℕ in atTop, weakRate F n δ ≤ (n+3:ℝ)/size F^(n+1) := by
  filter_upwards [light_decay odd] with n h
  apply (weak_cost odd s n).trans
  have t := mul_le_mul_of_nonneg_right h
    (one_div_nonneg.mpr (pow_nonneg (size_pos F).le (n+1)))
  rw [div_eq_mul_one_div ((n:ℝ)+3)]
  linarith
