module
public import N.Profile
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Binary
open Finset

theorem pascal_sum (d : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (d+2), ((d+1).choose j : ℤ) * f j =
      ∑ j ∈ range (d+1), (d.choose j : ℤ) * (f j + f (j+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_add,sum_add_distrib]
  rw [sum_range_succ' (fun j => (d.choose j : ℤ) * f j),
    sum_range_succ (fun j => (d.choose (j+1) : ℤ) * f (j+1))]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d),Nat.cast_zero,zero_mul,
    Nat.choose_zero_right,Nat.cast_one]
  ring

theorem variance (d : ℕ) :
    ∑ j ∈ range (d+1), (d.choose j : ℤ) * ((d:ℤ)-2*j)^2 = (d:ℤ)*2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pascal_sum d (fun j => (((d+1:ℕ):ℤ)-2*j)^2)]
    have w (j : ℕ) :
        (d.choose j : ℤ) * ((((d+1:ℕ):ℤ)-2*j)^2+(((d+1:ℕ):ℤ)-2*((j+1:ℕ):ℤ))^2) =
        2*((d.choose j : ℤ) * ((d:ℤ)-2*j)^2) + 2*(d.choose j : ℤ) := by
      push_cast
      ring
    simp only [w,sum_add_distrib,← mul_sum,ih,← Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    ring

theorem tail_count (d t g : ℕ) (u : 2*t+g ≤ d) :
    vol d t * g^2 ≤ d*2^d := by
  suffices w : ((vol d t:ℕ):ℤ)*(g:ℤ)^2 ≤ (d:ℤ)*2^d by exact_mod_cast w
  rw [← variance,vol,Nat.cast_sum,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show t+1 ≤ d+1 by omega)) (fun _ _ _ => by positivity))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a := mem_range.mp hj
  exact pow_le_pow_left₀ (by positivity) (by omega) _
