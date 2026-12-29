module
public import P.FullCost

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {p M M' b c u : ℝ} {m n : ℕ} {F : Type} [Field F] [Fintype F]

def blocked (p M : ℝ) (m : ℕ) := 1-(1-blank p M)^m

theorem block_split {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (m : ℕ) :
    pr (entries (bareLaw d m)) Bad = miss d m + blocked p (total w) m := by
  rw [miss_split h,blocked,sub_add_cancel]

theorem block_shift {b c u : ℝ} (v : 0 ≤ b) (a : b ≤ c) (s : c ≤ 1)
    (e : c-b ≤ u*c) (t : 0 ≤ u) (m : ℕ) : (1-b)^m - (1-c)^m ≤ u := by
  have r (m : ℕ) : (1-b)^m - (1-c)^m ≤ u*(1-(1-c)^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ]
      have y := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-c by linarith)
      have z := mul_le_of_le_one_right (sub_nonneg.mpr a)
        (pow_le_one₀ (show 0 ≤ 1-b by linarith) (by linarith) (n:=m))
      linarith only [y,z,e]
  exact (r m).trans (mul_le_of_le_one_right t (sub_le_self _
    (pow_nonneg (sub_nonneg.mpr s) _)))

theorem blocked_le (v : 0 ≤ p) (s : p ≤ 1/2) (a : 0 ≤ M') (b : M' ≤ M) (m : ℕ) :
    blocked p M' m ≤ blocked p M m + 2*p*(M-M') := by
  have l := v.trans (gap_bounds v s).1
  have d : blank p M' ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg l a))
  have t : blank p M ≤ blank p M' :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left b l))
  have o : gap p ≤ 2*p := (gap_bounds v s).2.trans (by nlinarith)
  have g : blank p M'-blank p M ≤ 2*p*(M-M')*blank p M' := by
    have y := blank_add p M' (M-M')
    rw [add_sub_cancel] at y
    rw [y]
    have h : 1-blank p (M-M') ≤ 2*p*(M-M') := by
      unfold blank
      linarith only [add_one_le_exp (-(gap p*(M-M'))),
        mul_le_mul_of_nonneg_right o (sub_nonneg.mpr b)]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ blank p M' from (exp_pos _).le)]
  have y := block_shift (show 0 ≤ blank p M from (exp_pos _).le) t d g
    (mul_nonneg (by positivity) (sub_nonneg.mpr b)) m
  unfold blocked
  linarith

theorem blocked_step (p M : ℝ) (m : ℕ) :
    blocked p M (m+1) = blocked p M m + blank p M*(1-blocked p M m) := by
  unfold blocked;rw [pow_succ];ring
