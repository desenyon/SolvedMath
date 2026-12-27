module
public import M.Mean

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv
variable {I : Type} [Fintype I] [LinearOrder I]

def avg3 (f : I → I → I → ℝ) (a b c : I) :=
  mean fun τ : Perm I => f (τ a) (τ b) (τ c)

theorem avg3_swap (f : I → I → I → ℝ) {a b c : I} (ac : a ≠ c) (bc : b ≠ c) :
    avg3 f a b c = avg3 f b a c := by
  unfold avg3
  rw [←mean_order (swap a b) (fun τ => f (τ a) (τ b) (τ c))]
  simp only [Perm.mul_apply,swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne ac.symm bc.symm]

theorem avg3_swap' (f : I → I → I → ℝ) {a b c : I} (ab : a ≠ b) (ac : a ≠ c) :
    avg3 f a b c = avg3 f a c b := by
  unfold avg3
  rw [←mean_order (swap b c) (fun τ => f (τ a) (τ b) (τ c))]
  simp only [Perm.mul_apply,swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne ab ac]

theorem six (f : I → I → I → ℝ) {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {u : ℝ} (h : ∀ x y z, x < y → y < z →
      f x y z + f x z y + f y x z + f y z x + f z x y + f z y x = u) :
    mean (fun τ : Perm I => f (τ a) (τ b) (τ c)) = u/6 := by
  have e (τ : Perm I) :
      f (τ a) (τ b) (τ c) + f (τ a) (τ c) (τ b) +
      f (τ b) (τ a) (τ c) + f (τ b) (τ c) (τ a) +
      f (τ c) (τ a) (τ b) + f (τ c) (τ b) (τ a) = u := by
    rcases lt_or_gt_of_ne (τ.injective.ne ab) with v|v
    · rcases lt_or_gt_of_ne (τ.injective.ne bc) with w|w
      · exact h _ _ _ v w
      rcases lt_or_gt_of_ne (τ.injective.ne ac) with t|t
      · rw [← h _ _ _ t w]; ring
      · rw [← h _ _ _ t v]; ring
    · rcases lt_or_gt_of_ne (τ.injective.ne ac) with w|w
      · rw [← h _ _ _ v w]; ring
      rcases lt_or_gt_of_ne (τ.injective.ne bc) with t|t
      · rw [← h _ _ _ t w]; ring
      · rw [← h _ _ _ t v]; ring
  have m := mean_congr e
  simp only [mean_add,mean_const] at m
  change avg3 f a b c + avg3 f a c b + avg3 f b a c + avg3 f b c a +
    avg3 f c a b + avg3 f c b a = u at m
  rw [←avg3_swap' f ac.symm bc.symm,←avg3_swap f ab bc.symm,
    ←avg3_swap' f ab.symm bc,←avg3_swap f ac bc,←avg3_swap' f ab ac] at m
  change avg3 f a b c = u/6
  linarith

theorem one_sixth {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    mean (fun τ : Perm I => if τ a < τ b ∧ τ b < τ c then (1:ℝ) else 0) = 1/6 := by
  apply six (fun x y z => if x < y ∧ y < z then 1 else 0) ab ac bc
  intro x y z xy yz
  simp [xy,yz,xy.not_gt,yz.not_gt,(xy.trans yz).not_gt]

theorem log_triple {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p q r : ℝ) :
    mean (fun τ : Perm I =>
      Real.log (p + (if τ a ≤ τ b then q else 0) + (if τ a ≤ τ c then r else 0))) =
    (Real.log (p+q+r) + Real.log (p+q+r) + Real.log (p+r) + Real.log (p+q) +
      Real.log p + Real.log p)/6 := by
  apply six (fun x y z =>
    Real.log (p + (if x ≤ y then q else 0) + (if x ≤ z then r else 0))) ab ac bc
  intro x y z xy yz
  simp [xy.le,yz.le,(xy.trans yz).le,xy.not_ge,yz.not_ge,(xy.trans yz).not_ge]

end Modulus
