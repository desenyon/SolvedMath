module
public import R.Regroup
@[expose] public section
noncomputable section
namespace Plane
open Finset
def base (k i : ℕ) : ℝ :=
  if i = k then sharp*fac (k+1) - (if k=0 then 0 else fac k)
  else (↑(k-i+(i-k):ℕ):ℝ)*fac (k-1)

def term (near : Bool) (x : ℕ → ℝ) : K := fun k i =>
  (base k i - (-1:ℝ)^i * corr near k)*x i*x (2*k-i)

theorem base_pair (u v e : ℕ) :
    base (u+v+e) (2*u+e) = off e u v + if u=v then diag e u else 0 := by
  unfold base off diag
  by_cases h : u = v
  · subst v
    rw [show u+u+e=2*u+e by omega]
    simp only [ite_true]
    split <;> ring
  · simp only [h,show 2*u+e ≠ u+v+e by omega,ite_false,add_zero,
      show u+v+e-(2*u+e)+(2*u+e-(u+v+e)) = u-v+(v-u) by omega]

theorem term_eq (near : Bool) (x : ℕ → ℝ) (e u v : ℕ) :
    term near x (u+v+e) (2*u+e) =
    coeff near e u v * x (2*u+e)*x (2*v+e) := by
  unfold term coeff defect
  rw [base_pair,pow_add,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,
    show 2*(u+v+e)-(2*u+e)=2*v+e by omega]
  ring

theorem block_pos (near : Bool) {n : ℕ} (hn : 40 ≤ n) (x : ℕ → ℝ)
    (hx : ∀ i, 2*n ≤ i → x i = 0) :
    0 ≤ ∑ k ∈ range (2*n), ∑ i ∈ range (2*k+1), term near x k i := by
  have h : ∀ k i, 2*n ≤ i ∨ 2*n+i ≤ 2*k → term near x k i = 0 := by
    rintro k i (a|a)
    · rw [term,hx i a,mul_zero,zero_mul]
    · rw [term,hx (2*k-i) (by omega),mul_zero]
  rw [←regroup _ h]
  simp only [term_eq]
  exact add_nonneg (coeff_pos near (by decide : 0 ≤ 1) hn (fun i => x (2*i+0)))
    (coeff_pos near (by decide : 1 ≤ 1) hn (fun i => x (2*i+1)))

theorem mirrored (k : ℕ) (f : ℕ → ℝ) (h : ∀ i ≤ k, f (2*k-i) = f i) :
    (∑ i ∈ range (2*k+1), f i) = f k + 2*∑ i ∈ range k, f i := by
  rw [show 2*k+1=k+1+k by omega,sum_range_add,sum_range_succ]
  have e : (∑ i ∈ range k, f (k+1+i)) = ∑ i ∈ range k, f i := by
    rw [←Finset.sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simpa only [show k+1+(k-1-i)=2*k-i by omega,show k+1+(k-(i+1))=2*k-i by omega]
      using h i hi.le
  rw [e]
  ring

theorem base_sum (k : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ range (2*k+1), base k i*x i*x (2*k-i)) =
    (sharp*fac (k+1) - (if k=0 then 0 else fac k))*x k^2 +
      fac (k-1) * ∑ i ∈ range k, 2*((k:ℝ)-i)*x i*x (2*k-i) := by
  rw [mirrored]
  · rw [show 2*k-k=k by omega,base,ite_eq_left rfl,sq,mul_assoc]
    congr 1
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [base,ite_eq_right hi.ne,show i-k=0 by omega,add_zero,Nat.cast_sub hi.le]
    ring
  · intro i hi
    rw [show 2*k-(2*k-i)=i by omega]
    by_cases e : i=k
    · simp [e,show 2*k-k=k by omega]
    simp only [base,e,show 2*k-i≠k by omega,ite_false,
      show k-(2*k-i)+(2*k-i-k)=k-i+(i-k) by omega]
    ring
end Plane
