module
public import S.Expand
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Four
open Finset Matrix
open scoped Kronecker

def bin (n k : ℕ) : ℝ := n.choose k
def mid (i : ℕ) := bin (2*i) i / 4^i
def splitWt (k i : ℕ) := mid i * mid (k-i)
def link (i j : ℕ) := bin (2*(i+j)) (2*i) / 4^(i+j)
def vals (k : ℕ) := ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
    splitWt k i * splitWt k j * link i j

def normalized (k : ℕ) := (simplex ⊗ₖ ones k).permanent / (fac k)^4

theorem fp (i : ℕ) : 0 < fac i := by unfold fac; positivity

theorem bin_fac {n k : ℕ} (h : k ≤ n) :
    bin n k * fac k * fac (n-k) = fac n := by
  unfold bin fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

theorem mid_fac (k : ℕ) : mid k * 4^k * fac k ^ 2 = fac (2*k) := by
  rw [mid,div_mul_cancel₀ _ (by positivity),sq,←mul_assoc]
  simpa only [show 2*k-k=k by omega] using bin_fac (show k ≤ 2*k by omega)

theorem link_fac (i j : ℕ) : link i j * 4^(i+j) * fac (2*i) * fac (2*j) = fac (2*(i+j)) := by
  rw [link,div_mul_cancel₀ _ (by positivity)]
  simpa only [show 2*(i+j)-2*i=2*j by omega] using bin_fac (show 2*i ≤ 2*(i+j) by omega)

theorem amp_fac {i k : ℕ} (hi : i ≤ k) :
    fac (2*i) * fac (2*(k-i)) * amp k i ^ 2 * 4^i =
      splitWt k i * fac k ^ 2 * 4^(2*k) := by
  rw [←mid_fac,←mid_fac,amp,mul_pow,← pow_mul, mul_comm (k-i) 2,pow_mul]
  rw [show (-2:ℝ)^2=4 by norm_num,splitWt,← bin_fac hi]
  change _ * _ * (_ * (bin k i)^2) * _ = _
  rw [show 2*k = (i+(k-i))+(i+(k-i)) by omega,pow_add (4:ℝ),pow_add (4:ℝ)]
  ring

theorem item {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    fac (2*(i+j)) * fac (2*(k-i)) * fac (2*(k-j)) * (amp k i * amp k j)^2 =
      4^(4*k) * fac k^4 * (splitWt k i * splitWt k j * link i j) := by
  rw [←link_fac,pow_add]
  calc
    _ = (fac (2*i) * fac (2*(k-i)) * amp k i ^ 2 * 4^i) *
        (fac (2*j) * fac (2*(k-j)) * amp k j ^ 2 * 4^j) * link i j := by ring
    _ = _ := by
      rw [amp_fac hi,amp_fac hj,show 4*k=2*k+2*k by omega,pow_add]
      ring

theorem formula (k : ℕ) : normalized k = ((4/3:ℝ)^4)^k * vals k := by
  have h : 3^(4*k) * (simplex ⊗ₖ ones k).permanent =
      4^(4*k) * fac k^4 * vals k := by
    rw [permanent_expanded,vals,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => item (by simpa using hi) (by simpa using hj)
  have := fp k
  rw [normalized,←pow_mul,div_pow]
  field_simp
  simpa only [mul_comm] using h

end Four
