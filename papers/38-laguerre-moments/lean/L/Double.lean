module
public import L.Convolution

@[expose] public section
noncomputable section
namespace Lag
open Finset Polynomial

def crossPoly : ℝ[X][X] := X * C (X+1) + C X

theorem cross_coeff (n i : ℕ) :
    (crossPoly^n).coeff i = (X+1)^i * X^(n-i) * C (bin n i) := by
  have e : crossPoly^n = ∑ j ∈ range (n+1),
      C ((X+1)^j * X^(n-j) * C (bin n j)) * X^j := by
    rw [crossPoly,add_pow]
    refine sum_congr rfl fun j _ => ?_
    simp only [bin,map_mul,map_pow,map_add,map_one,map_natCast,mul_pow]
    ring
  rw [e,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
  · intro j _ hji
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm hji),mul_zero]
  · intro hi
    have h : n < i := by simp only [mem_range] at hi;omega
    simp [bin,Nat.choose_eq_zero_of_lt h]

def diag (f : ℝ[X][X]) (n : ℕ) := (f.coeff n).coeff n

theorem diag_cross (n i : ℕ) :
    diag (crossPoly^(n+i)) n = bin n i * bin (n+i) n := by
  rw [diag,cross_coeff,Nat.add_sub_cancel_left,mul_comm _ (C _),coeff_C_mul,coeff_mul_X_pow']
  by_cases h : i ≤ n
  · rw [ite_eq_left h,coeff_X_add_one_pow,Nat.choose_symm h,mul_comm]; rfl
  simp [h,bin,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem diag_sum (n k : ℕ) :
    diag (crossPoly^n * (crossPoly+1)^k) n =
      ∑ i ∈ range (n+1), bin k i * (bin n i * bin (n+i) n) := by
  have e : crossPoly^n * (crossPoly+1)^k =
      ∑ i ∈ range (k+1), C (C (bin k i)) * crossPoly^(n+i) := by
    rw [add_pow,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [bin,pow_add,mul_comm,mul_assoc]
  rw [e,diag,finsetSum_coeff,finsetSum_coeff]
  simp only [coeff_C_mul,←diag_cross]
  let f := fun i => bin k i * diag (crossPoly^(n+i)) n
  change ∑ i ∈ range (k+1), f i = ∑ i ∈ range (n+1), f i
  rcases le_total k n with h|h
  · refine sum_subset (range_mono (by omega : k+1 ≤ n+1)) fun i _ hi => ?_
    simp only [mem_range] at hi
    simp [f,bin,Nat.choose_eq_zero_of_lt (show k < i by omega)]
  · symm
    refine sum_subset (range_mono (by omega : n+1 ≤ k+1)) fun i _ hi => ?_
    simp only [mem_range] at hi
    simp [f,diag_cross,bin,Nat.choose_eq_zero_of_lt (show n < i by omega)]

theorem diag_prod (n k : ℕ) :
    diag (crossPoly^n * (crossPoly+1)^k) n =
      ∑ j ∈ range (n+1), bin n j * bin (k+j) j * bin k (n-j) := by
  have he : crossPoly + 1 = (X+1) * C (X+1) := by simp [crossPoly];ring
  rw [diag,he,mul_pow,←map_pow,←mul_assoc,mul_comm _ (C _),coeff_C_mul,coeff_mul (crossPoly^n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range_succ_iff.mp hj
  dsimp only
  rw [cross_coeff,coeff_X_add_one_pow,
    show ((X+1)^k * ((X+1)^j * X^(n-j) * C (bin n j) * (k.choose (n-j):ℝ[X]))) =
       C (bin n j * bin k (n-j)) * ((X+1)^(k+j)*X^(n-j)) by
       simp only [bin,map_mul,map_natCast,pow_add];ring,
    coeff_C_mul,coeff_mul_X_pow',ite_eq_left (Nat.sub_le n j),Nat.sub_sub_self h,
    coeff_X_add_one_pow]
  unfold bin
  ring

end Lag
