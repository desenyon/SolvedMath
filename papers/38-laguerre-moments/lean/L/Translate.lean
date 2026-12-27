module
public import L.Convolution

@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory

theorem lag_extend {j k : ℕ} (h : j ≤ k) (z : ℝ) :
    laguerre j (-z) = ∑ i ∈ range (k+1), bin j i * z^i / fac i := by
  rw [laguerre,neg_neg]
  refine sum_subset (range_mono (by omega : j+1 ≤ k+1)) fun i _ hi => ?_
  simp only [mem_range] at hi
  simp [bin,Nat.choose_eq_zero_of_lt (show j < i by omega)]

theorem choose_sum {i k : ℕ} (h : i ≤ k) (r : ℝ) :
    ∑ j ∈ range (k+1), bin k j * r^j * bin j i = bin k i * r^i * (1+r)^(k-i) := by
  rw [←sum_range_add_sum_Ico _ (by omega : i ≤ k+1),sum_eq_zero (fun j hj => by
    simp [bin,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]),zero_add,
    sum_Ico_eq_sum_range,show k+1-i=k-i+1 by omega,add_comm 1 r,add_pow,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : bin k (i+j) * bin (i+j) i = bin k i * bin (k-i) j := by
    unfold bin
    exact_mod_cast (show k.choose (i+j) * (i+j).choose i = k.choose i * (k-i).choose j by
      rw [Nat.choose_mul (by omega : i ≤ i+j),Nat.add_sub_cancel_left])
  rw [one_pow]
  convert congrArg (fun x : ℝ => x * r^(i+j)) e using 1 <;> simp only [pow_add,bin] <;> ring

theorem lag_translate (k : ℕ) (r z : ℝ) (h : 0 < 1+r) :
    ∑ j ∈ range (k+1), bin k j * r^j * laguerre j (-z) =
    (1+r)^k * laguerre k (-(z*r/(1+r))) := by
  calc
    _ = ∑ j ∈ range (k+1), ∑ i ∈ range (k+1), bin k j * r^j * bin j i * (z^i / fac i) := by
      refine sum_congr rfl fun j hj => ?_
      rw [lag_extend (mem_range_succ_iff.mp hj),mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm,laguerre,neg_neg,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have le := mem_range_succ_iff.mp hi
      rw [←sum_mul,choose_sum le,show (1+r)^k = (1+r)^(k-i)*(1+r)^i by
        rw [←pow_add,Nat.sub_add_cancel le],div_pow,mul_pow]
      have hf := fp i
      field_simp
end Lag
