module
public import S.Beta
public import S.Link

@[expose] public section
noncomputable section
namespace Four
open Finset Real
open scoped ComplexConjugate
theorem fac_succ (k : ℕ) : fac (k+1) = (k+1:ℝ)*fac k := by
  simp [fac,Nat.factorial_succ]
@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]

theorem mid_step (i : ℕ) : 2*((i:ℝ)+1)*mid (i+1) = (2*(i:ℝ)+1)*mid i := by
  have h := mid_fac (i+1)
  rw [show 2*(i+1)=2*i+1+1 by omega,fac_succ (2*i+1),fac_succ (2*i),←mid_fac i,
    pow_succ,fac_succ] at h
  push_cast at h
  apply mul_right_cancel₀ (show (2:ℝ)*(i+1)*4^i*fac i^2 ≠ 0 by have := fp i;positivity)
  linear_combination h

theorem beta_left (i j : ℕ) :
    2*((i:ℝ)+j+1)*beta (i+1) j = (2*(i:ℝ)+1)*beta i j := by
  linear_combination (2*(i:ℝ)+1)*beta_sum i j - beta_bal i j

theorem beta_right (i j : ℕ) :
    2*((i:ℝ)+j+1)*beta i (j+1) = (2*(j:ℝ)+1)*beta i j := by
  linear_combination (2*(j:ℝ)+1)*beta_sum i j + beta_bal i j

theorem beta_fac (i j : ℕ) :
    fac (i+j) * beta i j = mid i * fac i * (mid j * fac j) := by
  induction i with
  | zero =>
    induction j with
    | zero => norm_num [beta,mean,mid,bin,intervalIntegral.integral_const,Real.pi_pos.ne']
    | succ j ih =>
      simp only [zero_add,fac_succ] at ih ⊢
      linear_combination
        fac j/2 * beta_right 0 j + ((2*(j:ℝ)+1)/2) * ih -
          mid 0 * fac 0 * fac j/2 * mid_step j
  | succ i ih =>
    rw [Nat.succ_add,fac_succ,fac_succ]
    push_cast
    linear_combination fac (i+j)/2 * beta_left i j + ((2*(i:ℝ)+1)/2) * ih -
      fac i * (mid j * fac j)/2 * mid_step i

theorem beta_wt {i k : ℕ} (h : i ≤ k) : bin k i * beta i (k-i) = splitWt k i := by
  have e := beta_fac i (k-i)
  rw [Nat.add_sub_of_le h,←bin_fac h] at e
  apply mul_right_cancel₀ (show fac i * fac (k-i) ≠ 0 by have := fp i; have := fp (k-i); positivity)
  unfold splitWt
  linear_combination e

theorem arc_poly (k : ℕ) (z : ℂ) :
    ave (fun x => (z * low x + high x)^k) = pairPoly k z := by
  let g := fun i x => z^i * (k.choose i:ℂ) * ((low x^i * high x^(k-i):ℝ):ℂ)
  have e (x : ℝ) : (z * low x + high x)^k = ∑ i ∈ range (k+1), g i x := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    push_cast
    ring
  simp_rw [e]
  rw [ave_sum _ g (by intros;unfold g;fun_prop)]
  unfold pairPoly
  refine sum_congr rfl fun i hi => ?_
  unfold g
  rw [ave_mul,mean_cast,←beta,←beta_wt (show i ≤ k by simpa using hi),bin]
  push_cast
  ring

end Four
