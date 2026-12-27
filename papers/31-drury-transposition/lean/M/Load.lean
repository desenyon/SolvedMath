module
public import M.Scale

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real
variable {n l s : ℕ}
theorem sqrt_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x^2+1=y^2) :
    1/x/y^2 ≤ 2*(1/x-1/y) ∧ x/y^2 ≤ 2*(y-x) := by
  have xy : x ≤ y := by nlinarith
  have hp : (y-x)*(y+x)=1 := by nlinarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    have g := mul_le_mul_of_nonneg_left xy (sub_nonneg.mpr xy)
    have u : 1 ≤ 2*y*(y-x) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right u hy.le]

def budget (l s : ℕ) : ℝ := 3*(1/√s - √s/√l)

theorem loss_step (l : ℕ) (hs : 1 ≤ s) :
    6*drop l s / (s+1:ℝ) ≤ budget l s - budget l (s+1) := by
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨a,b⟩ := sqrt_step (x:=√s) (y:=√(s+1:ℝ)) (by positivity) (by positivity)
    (by rw [sq_sqrt sp.le,sq_sqrt (by positivity)])
  rw [sq_sqrt (by positivity)] at a b
  have u := div_le_div_of_nonneg_right b (sqrt_nonneg (l:ℝ))
  unfold drop budget
  push_cast
  simp only [div_eq_mul_inv] at *
  linarith


variable [Start]

def idx (s : ℕ) := s+1-first
def load (n l : ℕ) : ℝ := ∑ s ∈ Icc first l, (s:ℝ) * height n l s ^ 2 / n
def part (s : ℕ) := (s:ℝ)/capAt s

theorem idx_pos (hs : first ≤ s) : 1 ≤ idx s := by unfold idx; omega

theorem idx_le (s : ℕ) : idx s ≤ s := by unfold idx; have := first_one; omega

theorem idx_succ (hs : first ≤ s) : idx (s+1) = idx s+1 := by unfold idx; omega

theorem tri_eq (hs : first ≤ s) : 2 * tri s = idx s * (s + first) := by
  induction s, hs using Nat.le_induction with
  | base => simp [tri,idx,two_mul]
  | succ s hs ih =>
    have u : idx s + first = s+1 := by unfold idx; omega
    rw [idx_succ hs,tri,sum_Icc_succ_top (show first ≤ s+1 by omega),mul_add,
      show 2 * (∑ x ∈ Icc first s, x) = _ from ih]
    nlinarith

theorem part_bounds (hs : first ≤ s) :
    0 ≤ part s ∧ part s ≤ 1/2 ∧ part s ≤ 2/(idx s:ℝ) := by
  have u : 0 < (idx s:ℝ) := by exact_mod_cast idx_pos hs
  have v : 0 < (capAt s:ℝ) := by exact_mod_cast cap_pos _
  unfold part
  refine ⟨by positivity,?_,?_⟩
  · field_simp; exact_mod_cast (by have := cap_low hs; omega : s*2 ≤ capAt s)
  · rw [div_le_div_iff₀ v u]
    exact_mod_cast (show s*idx s ≤ 2*capAt s by unfold capAt; nlinarith [tri_eq hs])

theorem log_gap (hs : first ≤ s) :
    log (capAt s) - log (capAt (s-1)) ≤ part s + 2*(part s)^2 := by
  have hm := first_one.trans hs
  have v : 0 < (capAt s:ℝ) := by exact_mod_cast cap_pos _
  have u : 0 < (capAt (s-1):ℝ) := by exact_mod_cast cap_pos _
  have r : capAt s = capAt (s-1) + s := by
    cases s with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel,capAt,tri]
      rw [sum_Icc_succ_top hs]; omega
  have e : (capAt s:ℝ) = capAt (s-1) + (s:ℝ) := by exact_mod_cast r
  have a : 2*(s:ℝ) ≤ capAt s := by exact_mod_cast cap_low hs
  rw [←log_div v.ne' u.ne']
  refine (log_le_sub_one_of_pos (div_pos v u)).trans ?_
  unfold part
  rw [e]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (s:ℝ) ≤ capAt (s-1) by linarith) (sq_nonneg (s:ℝ))]

theorem drop_idx (hs : first ≤ s) (hl : first^2 ≤ l) : drop l s ≤ 3 * drop l (idx s) := by
  have r : 0 < (idx s:ℝ) := by exact_mod_cast idx_pos hs
  have t : (idx s:ℝ) ≤ s := by exact_mod_cast idx_le s
  have b : 0 < (first:ℝ) := by exact_mod_cast first_one
  have u : (first:ℝ)^2 ≤ l := by exact_mod_cast hl
  have lp : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) u
  have a := one_div_le_one_div_of_le (sqrt_pos.mpr r) (sqrt_le_sqrt t)
  have h : (s:ℝ) ≤ idx s + (first:ℝ) := by
    exact_mod_cast (show s ≤ idx s + first by unfold idx; omega)
  have c : √(s:ℝ)/√l ≤ 2/√(idx s) + 2*√(idx s)/√l := by
    rcases le_total (first:ℝ) (idx s) with f|f
    · apply le_add_of_nonneg_of_le (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sqrt_le_iff,mul_pow,sq_sqrt r.le]; exact ⟨by positivity,by linarith⟩
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity),←sqrt_mul (by positivity),
        sqrt_le_iff,mul_pow,sq_sqrt lp.le]
      have g := mul_le_mul (show (s:ℝ) ≤ 2*first by linarith) f r.le (by positivity)
      exact ⟨by positivity,by nlinarith⟩
  unfold drop
  simp only [div_eq_mul_inv] at *
  linarith [show 0 ≤ √(idx s:ℝ) * (√(l:ℝ))⁻¹ by positivity]

end Remainder
