module
public import M.Probe

@[expose] public section
noncomputable section
namespace Remainder
open Modulus Real
variable {n l : ℕ}

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem array_pos (h : Scale n l) : 0 < (gram (array n l)).permanent.re := by
  have b : 0 < size (branch n l 0) := (fac_pos n).trans_le (anchor_size h)
  have e := branch_factor h
  have p := fac_pos n
  apply pos_of_mul_pos_right _ p.le
  rw [e]
  positivity

def lower (n : ℕ) := (log n - tax) / 2 - reserve

theorem array_large (h : Scale n l) :
    lower n * (gram (array n l)).permanent.re * size (probe n l)^2 ≤
      (quad (gram (array n l)) (probe n l)).re := by
  let B := size (branch n l 0)
  let U := size (project id (picked (array n l) (probe n l)))
  have b : 0 ≤ B := size_nn _
  have w : 0 ≤ load n l := by rw [←probe_load h]; positivity
  have e : load n l * B ≤ U + B * reserve := by
    refine (take_branch h).trans (add_le_add le_rfl ((error_bound h).trans ?_))
    exact mul_le_mul_of_nonneg_right (anchor_size h) (exp_pos _).le
  have v : (load n l / 2 - reserve)*(2*B^2)*load n l ≤ U^2 := by
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg w b),sq_nonneg (load n l * B - U)]
  have p : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  have z := extract_gram (array n l) (probe n l)
  rw [card_array h] at z
  apply le_of_mul_le_mul_left _ (mul_pos p (fac_pos n))
  calc
    _ = lower n * (fac n * (gram (array n l)).permanent.re) *
        ((n:ℝ) * size (probe n l)^2) := by ring
    _ = lower n * (2*B^2)*load n l := by rw [probe_load h,branch_factor h]
    _ ≤ (load n l/2-reserve)*(2*B^2)*load n l := by
      apply mul_le_mul_of_nonneg_right _ w
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold lower
      linarith only [load_large h]
    _ ≤ _ := (v.trans z).trans_eq (mul_assoc _ _ _).symm

theorem probe_pos (h : Scale n l) (hl : tax < log n) : 0 < size (probe n l)^2 := by
  have v := load_large h
  rw [←probe_load h] at v
  exact pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr hl) v) (Nat.cast_nonneg _)

end Remainder
