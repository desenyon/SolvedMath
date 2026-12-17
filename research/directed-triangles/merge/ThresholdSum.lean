import TwoParts

/-! Count all integer thresholds, including zero. The truncation
at the upper endpoint prevents a large degree at one vertex from
paying for the whole estimate. -/
open Finset
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type}

def above (S : Finset V) (f : V → ℤ) (b : ℤ) := S.filter fun i => b < f i

theorem count_above (S : Finset V) (p f : V → ℤ) (n : ℕ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ k ∈ range n, weight p (above S f k)) = ∑ i ∈ S, p i * min (n : ℤ) (f i) := by
  simp only [weight,above,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have e : (range n).filter (fun k : ℕ => (k : ℤ) < f i) = range (min n (f i).toNat) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul,mul_comm]
  have := hf i hi
  congr 1
  omega

theorem sum_drop (n : ℕ) :
    2*(∑ k ∈ range n, ((n : ℤ) - k)) = (n : ℤ)*(n+1) := by
  have e : 2*(∑ k ∈ range n, (k : ℤ)) = (n : ℤ)*(n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
      ring
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_sub,e]
  ring

theorem threshold_sum (S : Finset V) (p f : V → ℤ) {b : ℤ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (bound : ∀ k : ℤ, 0 ≤ k → k < b → b ≤ k + 2 * weight p (above S f k)) :
    b*(b+1) ≤ 4*(∑ i ∈ S, p i * min b (f i)) := by
  have e := Int.toNat_of_nonneg hb
  have step (j : ℕ) (m : j ∈ range b.toNat) :
      (b.toNat : ℤ) - j ≤ 2 * weight p (above S f j) := by
    rw [mem_range] at m
    have := bound j (by omega) (by omega)
    omega
  have le := sum_le_sum step
  rw [← mul_sum,count_above S p f _ hf] at le
  have h := sum_drop b.toNat
  rw [e] at le h
  omega

end
end Triangle.Strict
