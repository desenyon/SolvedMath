module
public import E.Shape

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Real
open scoped Classical

theorem factorial_bound (j : ℕ) :
    (j.factorial:ℝ) ≤ ((j:ℝ)+1)*((j:ℝ)+1)^j*exp (-j:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let x : ℝ := (j:ℝ)+1
    have p : 0 < x := by unfold x;positivity
    have g : exp 1 ≤ ((x+1)/x)^(j+2) := by
      have a := log_le_sub_one_of_pos (by positivity : 0 < x/(x+1))
      rw [log_div p.ne' (by positivity)] at a
      have h : 1 ≤ (x+1)*log ((x+1)/x) := by
        rw [log_div (by positivity) p.ne']
        field_simp at a
        linarith only [a]
      have b := exp_le_exp.mpr h
      rw [show x+1 = ((j+2:ℕ):ℝ) by simp [x];ring] at b
      rw [exp_nat_mul,exp_log (by positivity : 0 < ((j+2:ℕ):ℝ)/x)] at b
      convert b using 2
      simp [x];ring
    rw [div_pow,le_div_iff₀ (by positivity)] at g
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,neg_add,exp_add]
    refine (mul_le_mul_of_nonneg_left ih p.le).trans ?_
    have y := mul_le_mul_of_nonneg_right g (exp_pos (-j-1:ℝ)).le
    rw [mul_right_comm,← exp_add,show (1:ℝ)+(-j-1)= -j by ring] at y
    rw [sub_eq_add_neg,exp_add,pow_succ,pow_succ,pow_succ,pow_succ] at y
    change x*(x*x^j*_) ≤ (x+1)*(x+1)^(j+1)*_
    rw [pow_succ]
    linarith only [y]

theorem mode_exists (μ : ℝ) (p : 0 ≤ μ) :
    ∃ j : ℕ, (j:ℝ) ≤ μ ∧ μ ≤ j+2 ∧
      (j.factorial:ℝ) ≤ ((j:ℝ)+1)*μ^j*exp (-j:ℝ) := by
  by_cases a : 2 ≤ μ
  · let j := ⌊μ-1⌋₊
    have h : (j:ℝ) ≤ μ-1 := Nat.floor_le (by linarith)
    have t : μ-1 < j+1 := Nat.lt_floor_add_one _
    refine ⟨j,by linarith,by linarith,(factorial_bound j).trans ?_⟩
    gcongr
    linarith
  exact ⟨0,by simpa,by push_cast;linarith,by simp⟩

theorem mode_cancel {μ f u v : ℝ} {j : ℕ} (_p : 0 ≤ μ) (h : μ ≤ j+2)
    (g : (j.factorial:ℝ) ≤ ((j:ℝ)+1)*μ^j*exp (-j:ℝ))
    (s : exp (-μ-1) ≤ f) (v0 : 0 ≤ v)
    (a : μ^j*u ≤ (j.factorial:ℝ)*v) : u ≤ exp 3*(j+1)*v*f := by
  have x : 0 < μ^j := by
    have y : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    by_contra! q
    exact (y.trans_le (g.trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) q) (exp_pos _).le))).false
  have b : exp (-j:ℝ) ≤ exp 3*f := by
    apply le_trans _ (mul_le_mul_of_nonneg_left s (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  apply le_of_mul_le_mul_left _ x
  apply a.trans
  apply (mul_le_mul_of_nonneg_right g v0).trans
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ ((j:ℝ)+1)*μ^j*v by positivity)]
