module
public import R.Newton
@[expose] public section
noncomputable section
namespace Plane
open Finset

def moments (m : ℕ → ℝ) (i : ℕ) := fac i * m i
def adjustment (near : Bool) (k : ℕ) := (-1:ℝ)^k*corr near k
variable {m : ℕ → ℝ}

theorem mpos (h : Shape (moments m)) (i : ℕ) : 0 ≤ m i :=
  nonneg_of_mul_nonneg_right (h.pos i) (fp i)

theorem adj_abs (k : ℕ) : |adjustment true k| ≤ fac k := by
  simpa [adjustment,corr,abs_mul,abs_pow,fac] using hc_bound k

theorem decay (h : Shape (moments m)) (hs : 4*moments m 3 < moments m 2)
    {i : ℕ} (hi : 2 ≤ i) : 4*moments m (i+1) ≤ moments m i := by
  have hp : 0 < moments m 2 := by linarith [h.pos 3]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h.minor 2 i hi,mul_le_mul_of_nonneg_right hs.le (h.pos i)]

theorem small_sum (h : Shape (moments m)) (hs : 4*moments m 3 < moments m 2)
    {n : ℕ} (hn : 5 ≤ n) :
    2*moments m n ≤ ∑ i ∈ range n, adjustment true i * m i := by
  induction n,hn using Nat.le_induction with
  | base =>
    have a := decay h hs (show 2 ≤ 3 by decide)
    have b := decay h hs (show 2 ≤ 4 by decide)
    have e : moments m 3 = 6*m 3 := by norm_num [moments,fac,Nat.factorial]
    norm_num [sum_range_succ,adjustment,corr,hc3]
    linarith only [a,b,e,mpos h 3,mul_le_mul_of_nonneg_right sharp_lo (mpos h 3)]
  | succ n hn ih =>
    rw [sum_range_succ]
    have a : -moments m n ≤ adjustment true n * m n := by
      rw [moments,←neg_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mp (adj_abs n)).1 (mpos h n)
    linarith only [ih,a,decay h hs (show 2 ≤ n by omega),h.pos n]

theorem large_sum (h : Shape (moments m)) (hs : moments m 2 ≤ 4*moments m 3)
    {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ ∑ i ∈ range n, adjustment false i * m i := by
  induction n,hn using Nat.le_induction with
  | base =>
    norm_num [moments,fac,Nat.factorial] at hs
    norm_num [sum_range_succ,adjustment,corr]
    linarith [mpos h 2]
  | succ n hn ih =>
    rw [sum_range_succ]
    simp only [adjustment,corr,Bool.false_eq_true,show n ≠ 3 by omega,show n ≠ 2 by omega,ite_false,mul_zero,zero_mul,add_zero] at *
    exact ih

theorem correction_pos (h : Shape (moments m)) {n : ℕ} (hn : 5 ≤ n) :
    ∃ near, 0 ≤ ∑ i ∈ range n, adjustment near i * m i := by
  rcases le_or_gt (moments m 2) (4*moments m 3) with hs|hs
  · exact ⟨false,large_sum h hs (by omega)⟩
  · exact ⟨true,(mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.pos n)).trans (small_sum h hs hn)⟩
end Plane
