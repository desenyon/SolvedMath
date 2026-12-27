module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real

class Start where
  first : ℕ
  two : 2 ≤ first
export Start (first)
variable [Start]

theorem first_lb : 2 ≤ first := Start.two
theorem first_one : 1 ≤ first := by have := first_lb; omega

def tri (l : ℕ) := ∑ s ∈ Icc first l, s
def capAt (s : ℕ) := tri s + first

theorem tri_le (s : ℕ) : tri s ≤ s^2 := by
  refine (sum_le_sum (s:=Icc first s) (fun i hi => (mem_Icc.mp hi).2)).trans ?_
  rw [sum_const,Nat.card_Icc,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ (by have := first_one; omega)

theorem cap_pos (s : ℕ) : 0 < capAt s := by unfold capAt; have := first_lb; omega

theorem cap_top {s : ℕ} (hs : first ≤ s) : capAt s ≤ 2*s^2 := by
  unfold capAt
  have := tri_le s
  have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) s
  omega

theorem cap_low {s : ℕ} (hs : first ≤ s) : 2*s ≤ capAt s := by
  induction s, hs using Nat.le_induction with
  | base => simp [capAt,tri,two_mul]
  | @succ s hs ih =>
    unfold capAt tri at *
    rw [sum_Icc_succ_top (by omega : first ≤ s+1)]
    have := first_lb
    omega

def width (n : ℕ) := Nat.findGreatest (fun l => 1000000*l^2 ≤ n) n

structure Scale (n l : ℕ) : Prop where
  pos : 1 ≤ l
  lo : 1000000*l^2 ≤ n
  hi : n < 1000000*(l+1)^2

omit [Start] in
theorem width_ok {n : ℕ} (hn : 1000000 ≤ n) : Scale n (width n) := by
  have h : 1 ≤ n := by omega
  have g : 1000000 * 1^2 ≤ n := hn
  have hu : 1000000*(width n)^2 ≤ n := Nat.findGreatest_spec
    (P:=fun l => 1000000*l^2 ≤ n) h g
  have hw : width n < n := by
    have : width n ≤ width n ^ 2 := Nat.le_self_pow (by decide) _
    omega
  refine ⟨?_,hu,lt_of_not_ge ?_⟩
  · by_contra! a
    exact Nat.findGreatest_is_greatest (P:=fun l => 1000000*l^2 ≤ n) a h g
  · exact Nat.findGreatest_is_greatest (P:=fun l => 1000000*l^2 ≤ n)
      (Nat.lt_succ_self (width n)) hw

variable {n l s : ℕ}

theorem Scale.room (h : Scale n l) : 2 * tri l < n := by
  have := tri_le l
  have := h.lo
  have : 0 < l^2 := pow_pos h.pos _
  omega

theorem Scale.wide (h : Scale n l) (sl : s ≤ l) : 131072*l^2 ≤ n - tri s := by
  have := tri_le s
  have := h.lo
  have : s^2 ≤ l^2 := Nat.pow_le_pow_left sl _
  omega

def drop (l s : ℕ) : ℝ := (1/√s + √s/√l)/4
def side (l s : ℕ) := drop l s / 4
def axis (l s : ℕ) := 1 - drop l s
def height (n l s : ℕ) : ℝ := √(↑(n - tri s) : ℝ) * axis l s / √(capAt s)

omit [Start] in
theorem drop_bounds (hs : 1 ≤ s) (sl : s ≤ l) :
    1/√s/4 ≤ drop l s ∧ drop l s ≤ 1/2 := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht : (1:ℝ) ≤ √s := (le_sqrt (by norm_num) (by positivity)).mpr (by simpa)
  have hl : √s ≤ √l := sqrt_le_sqrt (by exact_mod_cast sl)
  have a := (div_le_one (show 0 < √s by linarith)).mpr ht
  have b := (div_le_one (show 0 < √l by linarith)).mpr hl
  unfold drop
  constructor <;> linarith [show 0 ≤ √s / √l by positivity]

omit [Start] in
theorem side_nn (l s : ℕ) : 0 ≤ side l s := by unfold side drop; positivity

omit [Start] in
theorem axis_pos (hs : 1 ≤ s) (sl : s ≤ l) : 0 < axis l s := by
  unfold axis
  linarith [(drop_bounds hs sl).2]

theorem height_nn (n : ℕ) (hs : 1 ≤ s) (sl : s ≤ l) : 0 ≤ height n l s := by
  have := axis_pos hs sl
  unfold height
  positivity

theorem side_fourth (h : Scale n l) (hs : first ≤ s) (sl : s ≤ l) :
    (capAt s : ℝ) ≤ (↑(n - tri s) : ℝ) * side l s ^ 4 := by
  have lp : (0:ℝ) < l := by exact_mod_cast h.pos
  have w : 131072*(l:ℝ)^2 ≤ ↑(n - tri s) := by exact_mod_cast h.wide sl
  have ds : √s/√l/16 ≤ side l s := by
    unfold side drop
    linarith [show 0 ≤ 1/√s by positivity]
  calc
    (capAt s:ℝ) ≤ 2*(s:ℝ)^2 := by exact_mod_cast cap_top hs
    _ = 131072*(l:ℝ)^2 * (√s/√l/16)^4 := by
      rw [div_pow,div_pow,show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul (√(l:ℝ)),
        sq_sqrt (Nat.cast_nonneg _),sq_sqrt lp.le]
      field_simp; ring
    _ ≤ _ := mul_le_mul w (pow_le_pow_left₀ (by positivity) ds _) (by positivity) (by positivity)

theorem height_sq (n l s : ℕ) :
    (capAt s:ℝ) * height n l s ^ 2 = (↑(n - tri s):ℝ) * axis l s ^ 2 := by
  have : (0:ℝ) < capAt s := by exact_mod_cast cap_pos s
  rw [height,div_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt this.le]
  field_simp

end Remainder
