module
public import K.Chiral
@[expose] public section
noncomputable section
namespace Orbit
open Complex

theorem real_tail (u : ℂ) (hu : ‖u‖=1) (N : ℕ)
    (h : ∀ n ≥ N, -(1:ℝ)/8 ≤ (u^n).re) : u = 1 := by
  have dbl (n : ℕ) : (u^(n+n)).re = 2*(u^n).re^2 - 1 := by
    have t := Complex.sq_norm (u^n)
    rw [norm_pow,hu,one_pow,one_pow,normSq_apply] at t
    rw [pow_add,mul_re]
    nlinarith
  have pos (n : ℕ) (hn : N ≤ n) : 1/2 ≤ (u^n).re := by
    have a := h (n+n) (by omega)
    rw [dbl] at a
    nlinarith [h n hn]
  have ident (n : ℕ) (hn : N ≤ n) : u^n = 1 := by
    have t := Complex.sq_norm (u^n)
    rw [norm_pow,hu,one_pow,one_pow,normSq_apply] at t
    have b : (u^n).re = 1 := by
      by_contra ne
      have g : 0 < 1-(u^n).re := sub_pos.mpr (lt_of_le_of_ne (by nlinarith [sq_nonneg (u^n).im]) ne)
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / (1-(u^n).re)) (show (1:ℝ) < 2 by norm_num)
      rw [div_lt_iff₀ g] at hk
      have grow (j : ℕ) : ∃ m ≥ N, 2^j * (1-(u^n).re) ≤ 1-(u^m).re := by
        induction j with
        | zero => exact ⟨n,hn,by simp⟩
        | succ j ih =>
          obtain ⟨m,hm,he⟩ := ih
          refine ⟨m+m,by omega,?_⟩
          rw [dbl,pow_succ]
          have l := (abs_le.mp (abs_re_le_norm (u^m))).2
          rw [norm_pow,hu,one_pow] at l
          nlinarith [pos m hm]
      obtain ⟨m,hm,he⟩ := grow k
      linarith [pos m hm]
    apply Complex.ext
    · exact b
    · rw [b] at t
      simp only [one_im]
      nlinarith
  have a := ident (N+1) (by omega)
  rwa [pow_succ,ident N le_rfl,one_mul] at a

theorem neg_mult (z : ℂ) (hz : z.im ≠ 0) {r L : ℝ} (hr : 0 < r)
    (hg : r < z.re) (hl : 0 < L) : ∃ n : ℕ, 0 < n ∧ (z^n).re < -L * r^n := by
  have f := hg.trans_le (le_trans (le_abs_self _) (abs_re_le_norm z))
  have h := hr.trans f
  let u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u,div_self h.ne']
  have e : (‖z‖ : ℂ) * u = z := mul_div_cancel₀ _ (ofReal_ne_zero.mpr h.ne')
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/(8*L) by positivity)
    (show r / ‖z‖ < 1 from (div_lt_one h).mpr f)
  by_contra! fail
  have tail (n : ℕ) (hn : k+1 ≤ n) : -1/8 ≤ (u^n).re := by
    have a := lt_of_le_of_lt (pow_le_pow_of_le_one (div_pos hr h).le
      ((div_lt_one h).mpr f).le (show k ≤ n by omega)) hk
    rw [div_pow,div_lt_div_iff₀ (pow_pos h _) (by positivity)] at a
    have b := fail n (by omega)
    have c : (z^n).re = ‖z‖^n * (u^n).re := by
      conv_lhs => rw [←e,mul_pow,←ofReal_pow,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    apply le_of_mul_le_mul_left _ (pow_pos h n)
    rw [c] at b
    linarith
  rw [real_tail u hu _ tail,mul_one] at e
  exact hz (by rw [← e,ofReal_im])
end Orbit
