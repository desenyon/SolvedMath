module
public import P.Rows

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {n m : ℕ}
  {p w D : ℝ} {d : Dist (Cell F)}

def inc (d : Dist (Cell F)) (m : ℕ) := (1-solo d (m+1)) - (1-solo d m)

omit [Field F] in
theorem inc_eq (d : Dist (Cell F)) (m : ℕ) :
    inc d m = solo d m * (1 - pr d (fun x => x.2=false)) := by
  unfold inc solo
  rw [pow_succ];ring

omit [Field F] in
theorem inc_pos (d : Dist (Cell F)) (m : ℕ) : 0 ≤ inc d m := by
  rw [inc_eq]
  exact mul_nonneg (pow_nonneg (pr_nonneg _ _) _) (sub_nonneg.mpr (pr_le _ _))

theorem clean_le (d : Dist (Cell F)) (m : ℕ) : pr d clean * solo d m ≤ inc d m := by
  have a : pr d clean ≤ 1 - pr d (fun x => x.2=false) := by
    rw [pr,pr,← avg_const d 1,← avg_sub]
    apply avg_le
    intro x
    rcases x with ⟨t,_|_⟩ <;> simp [clean,ind]
    split <;> norm_num
  rw [inc_eq,mul_comm]
  exact mul_le_mul_of_nonneg_left a (pow_nonneg (pr_nonneg _ _) _)

theorem clean_single (h : Good p 1 d) (m : ℕ) :
    pr d clean * solo d m = inc d m := by
  apply le_antisymm (clean_le _ _)
  have a : 1 - pr d (fun x => x.2=false) ≤ pr d clean := by
    rw [pr,pr,← avg_const d 1,← avg_sub]
    apply avg_support
    intro x g
    cases u : x.2 with
    | false => simp [clean,u,ind]
    | true => simp [clean,u,h.single rfl _ g u,ind]
  rw [inc_eq,mul_comm (pr d clean)]
  exact mul_le_mul_of_nonneg_left a (pow_nonneg (pr_nonneg _ _) _)

theorem solo_rep (h : Good p w d) (m : ℕ) (_a : p < 1) :
    solo d m = exp (m*log (1-p)*w) := by
  rw [solo,h.none,blank,gap,← exp_nat_mul]
  congr 1;ring

theorem solo_le (h : Good p w d) (m : ℕ) (a : 0 ≤ p) (b : p < 1) :
    solo d m ≤ (1-p)^m := by
  rw [solo_rep h m b,← exp_log (sub_pos.mpr b),← exp_nat_mul,exp_log (sub_pos.mpr b)]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonpos_left h.low (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg m) (log_nonpos (sub_nonneg.mpr b.le) (by linarith)))
  simpa only [mul_one] using u

theorem leakage (h : Good p w d) (m : ℕ) (a : 0 ≤ p) (b : p < 1) :
    inc d m - pr d clean * solo d m ≤ ((1-p)^m)^2 := by
  rcases h.tag with g|g
  · subst w
    rw [clean_single h,sub_self]
    exact sq_nonneg _
  refine (sub_le_self _ (mul_nonneg (pr_nonneg _ _) (pow_nonneg (pr_nonneg _ _) _))).trans ?_
  rw [inc_eq]
  refine (mul_le_of_le_one_right (pow_nonneg (pr_nonneg _ _) _)
    (sub_le_self _ (pr_nonneg _ _))).trans ?_
  change solo d m ≤ _
  rw [solo_rep h m b,← exp_log (sub_pos.mpr b),← exp_nat_mul,← exp_nat_mul,exp_log (sub_pos.mpr b)]
  apply exp_le_exp.mpr
  push_cast
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonpos_left g (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (log_nonpos (sub_nonneg.mpr b.le) (by linarith)))
