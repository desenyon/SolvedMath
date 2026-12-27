module
public import M.LoadStep

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real
variable [Start] {n l : ℕ}

theorem width_comp (h : Scale n l) (hl : first^2 ≤ l) :
    log n ≤ log 16000000 + log (capAt l) := by
  have hp := first_lb
  have hu : 2*first ≤ l := by nlinarith
  have f : first ≤ l := by omega
  have t : l ≤ 2*idx l := by unfold idx; omega
  have c : l^2 ≤ 4*capAt l := by
    unfold capAt
    nlinarith [tri_eq f,Nat.mul_le_mul_left l t]
  have d : n ≤ 16000000*capAt l := by nlinarith [h.hi,h.pos]
  have v : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.room; omega)
  have a : 0 < (capAt l:ℝ) := by exact_mod_cast cap_pos _
  rw [←log_mul (by norm_num) a.ne']
  exact log_le_log v (by exact_mod_cast d)

theorem cost_total (h : Scale n l) :
    budget l (idx first) - budget l (idx (l+1)) ≤ 6 := by
  have lt : idx (l+1) ≤ l := by unfold idx; have := first_lb; omega
  have lp : 0 < (l:ℝ) := by exact_mod_cast h.pos
  have a := sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr lt)
  have b := (div_le_one (sqrt_pos.mpr lp)).mpr a
  unfold budget
  rw [show idx first = 1 by unfold idx; omega,Nat.cast_one,sqrt_one]
  linarith [show 0 ≤ 1/√(l:ℝ) by positivity,show 0 ≤ 1/√(idx (l+1):ℝ) by positivity]

def tax := log 16000000 + 120

theorem load_large (h : Scale n l) (hl : first^2 ≤ l) :
    log n - log first - tax ≤ load n l := by
  have hf := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) first).trans hl
  let F := fun i => log (capAt (i-1)) + 20*budget l (idx i)
  have b : F (l+1) - F first ≤ load n l := by
    rw [←sum_Icc_sub hf,load]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs,sl⟩ := mem_Icc.mp hs
    simpa only [F,Nat.add_sub_cancel] using load_step h hl hs sl
  have a : capAt (first-1) = first := by
    have := first_lb
    simp [capAt,tri,Icc_eq_empty_of_lt (by omega : first-1 < first)]
  simp only [F,Nat.add_sub_cancel,a] at b
  unfold tax
  linarith only [b,cost_total h,width_comp h hl]

end Remainder
