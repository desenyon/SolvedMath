module
public import L.Double
public import L.Mode

@[expose] public section
noncomputable section
namespace Lag
open Finset Real

theorem choose_match {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    bin n j * bin j (n-i) = bin n i * bin i (n-j) := by
  unfold bin
  by_cases h : n-i ≤ j
  · rw [←Nat.cast_mul,Nat.choose_mul h,Nat.choose_symm hi,Nat.sub_sub_self hi,
      show j-(n-i) = i-(n-j) by omega,Nat.choose_symm (show n-j ≤ i by omega),Nat.cast_mul]
  · rw [Nat.choose_eq_zero_of_lt (show j < n-i by omega),
      Nat.choose_eq_zero_of_lt (show i < n-j by omega)]
    simp

theorem vand (k j n : ℕ) :
    bin (k+j) n = ∑ i ∈ range (n+1), bin k i * bin j (n-i) := by
  unfold bin
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

def central (k n : ℕ) := ∑ j ∈ range (n+1), bin n j ^ 2 * bin (k+j) n

theorem central_eq (k n : ℕ) :
    central k n = ∑ j ∈ range (n+1), bin n j * bin (k+j) j * bin k (n-j) := by
  rw [←diag_prod,diag_sum,central]
  simp_rw [vand k _ n,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [vand n i n,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  linear_combination bin k i * bin n j * choose_match (mem_range_succ_iff.mp hi)
      (mem_range_succ_iff.mp hj)

theorem lag_series (k : ℕ) (z : ℝ) :
    HasSum (fun n => bin k n * z^n / fac n) (laguerre k (-z)) := by
  rw [laguerre,neg_neg]
  apply hasSum_sum_of_ne_finset_zero
  intro b hb
  simp only [mem_range] at hb
  simp [bin,Nat.choose_eq_zero_of_lt (show k < b by omega)]

theorem square_series (k : ℕ) (d t : ℝ) :
    HasSum (fun n => central k n * ((2*d*t)^n / fac n)) (wave d k t ^ 2) := by
  let z := 2*d*t
  have h := hasSum_sum_range_mul_of_summable_norm (lag_sum k z).summable.norm
    (lag_series k z).summable.norm
  rw [(lag_sum k z).tsum_eq,(lag_series k z).tsum_eq,
    show exp z * laguerre k (-z) * laguerre k (-z) = wave d k t ^ 2 by
      rw [wave,sq,show exp z = exp (d*t)*exp (d*t) by rw [←exp_add];unfold z;ring_nf]
      unfold z
      ring] at h
  refine h.congr_fun fun n => ?_
  rw [central_eq,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hle := mem_range_succ_iff.mp hj
  have hf := fp n
  have hg := fp j
  have hh := fp (n-j)
  change _ * (z^n / fac n) = _
  field_simp
  rw [←bin_fac hle,show z^n = z^j*z^(n-j) by rw [←pow_add,Nat.add_sub_of_le hle]]
  ring
end Lag
