module
public import M.Numeric

@[expose] public section
noncomputable section
namespace Modulus
open Real Set

def partialExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-x)^k/k.factorial

def partialEin (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, -(-x)^(k+1)/((k+1).factorial * (k+1:ℝ))

theorem partialExp_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (partialExp (n+1)) (-(partialExp n x)) x := by
  induction n with
  | zero =>
    have e : partialExp 1 = fun t => 1 + (-t) := by
      funext t; norm_num [partialExp,Finset.sum_range_succ]
    rw [e,show partialExp 0 x = 1 by simp [partialExp]]
    exact (hasDerivAt_id' x).neg.const_add 1
  | succ n ih =>
    have e : partialExp (n+1+1) = fun t =>
        partialExp (n+1) t + (-t)^(n+2)/(n+2).factorial := by
      funext t
      rw [partialExp,Finset.sum_range_succ]; rfl
    rw [e]
    convert ih.add ((((hasDerivAt_id' x).neg).pow (n+2)).div_const ((n+2).factorial:ℝ)) using 1
    rw [partialExp,Finset.sum_range_succ,←partialExp,Nat.factorial_succ (n+1)]
    push_cast
    simp only [Pi.neg_apply,show (n:ℝ)+1+1=n+2 by ring]
    field_simp
    ring

theorem partialEin_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (partialEin n) ((1-partialExp n x)/x) x := by
  induction n with
  | zero =>
    rw [show partialEin 0 = fun _ => 0 by funext; simp [partialEin]]
    simpa [partialExp] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have e : partialEin (n+1) = fun t =>
        partialEin n t + -(-t)^(n+1)/((n+1).factorial * (n+1:ℝ)) := by
      funext t; rw [partialEin,Finset.sum_range_succ]; rfl
    rw [e]
    convert ih.add (((((hasDerivAt_id' x).neg).pow (n+1)).neg).div_const
      ((n+1).factorial * (n+1:ℝ))) using 1
    rw [partialExp,Finset.sum_range_succ,←partialExp,pow_succ]
    simp only [Pi.neg_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem partialExp_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n*(partialExp n x - exp (-x)) := by
  induction n generalizing x with
  | zero =>
    simp only [partialExp,zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,one_mul,sub_nonneg]
    exact exp_le_one_iff.mpr (by linarith)
  | succ n ih =>
    let f := fun t : ℝ => (-1:ℝ)^(n+1)*(partialExp (n+1) t - exp (-t))
    have der (t : ℝ) : HasDerivAt f ((-1:ℝ)^n*(partialExp n t-exp (-t))) t := by
      unfold f
      convert ((partialExp_deriv n t).sub (hasDerivAt_id' t).neg.exp).const_mul
        ((-1:ℝ)^(n+1)) using 1
      rw [pow_succ,Pi.neg_apply]; ring
    have h : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun t _ => (der t).continuousAt.continuousWithinAt)
        (fun t _ => (der t).hasDerivWithinAt)
      exact fun t ht => ih (interior_subset ht)
    have e : f 0 = 0 := by
      simp [f,partialExp,Finset.sum_range_succ']
    exact e ▸ h (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx hx

end Modulus
