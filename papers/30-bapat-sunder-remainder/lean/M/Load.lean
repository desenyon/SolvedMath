module
public import M.Scale

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real
variable {n l s : ℕ}

def load (n l : ℕ) : ℝ := ∑ s ∈ Icc 1 l, (s:ℝ) * height n l s ^ 2 / n

theorem jac_loss (h : Scale n l) (hs : 1 ≤ s) (sl : s ≤ l) :
    (tri s:ℝ) ≤ n * drop l s := by
  have d := side_nn l s
  have u : side l s ≤ 1/2 := by unfold side; linarith [(drop_bounds hs sl).2]
  have v : side l s ^4 ≤ drop l s := by
    have b := pow_le_of_le_one d (show side l s ≤ 1 by linarith) (by decide : (4:ℕ) ≠ 0)
    unfold side at *
    linarith
  exact (side_fourth h sl).trans (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) v
    (by positivity) (by positivity))

theorem load_one (h : Scale n l) (hs : 1 ≤ s) (sl : s ≤ l) :
    2/((s:ℝ)+1) - 6 * drop l s / (s+1) ≤ (s:ℝ)*height n l s ^2 / n := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  have tn : tri s ≤ n := by
    have := tri_le s
    have := h.lo
    have := Nat.pow_le_pow_left sl 2
    omega
  have f := height_sq n l hs
  rw [Nat.cast_sub tn,axis] at f
  have g : 2*(tri s:ℝ) = s*(s+1:ℝ) := by exact_mod_cast tri_sum s
  have v : 0 ≤ (s:ℝ) := by positivity
  have sq := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr tn)) (sq_nonneg (drop l s))
  have p : 0 ≤ (tri s:ℝ)*drop l s := by unfold drop; positivity
  field_simp
  linarith only [sq,p,jac_loss h hs sl,f,congrArg (· * height n l s ^ 2) g]

theorem log_step (s : ℕ) :
    log (((s+1:ℕ):ℝ)+1) - log (s+1:ℝ) ≤ 1/(s+1:ℝ) := by
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  push_cast
  field_simp
  linarith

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


theorem budget_cost (hl : 1 ≤ l) : budget l 1 - budget l (l+1) ≤ 9 := by
  have lp : (1:ℝ) ≤ l := by exact_mod_cast hl
  have a : √((l:ℝ)+1) ≤ 2*√l := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    constructor
    · positivity
    · linarith
  have b := (div_le_iff₀ (show 0 < √l by positivity)).mpr a
  unfold budget
  push_cast
  rw [sqrt_one]
  linarith [show 0 ≤ 1/√l by positivity,show 0 ≤ 1/√((l:ℝ)+1) by positivity]

theorem width_log (h : Scale n l) :
    log n ≤ log 1000000 + 2*log (((l+1:ℕ):ℝ)+1) := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  have hh : (n:ℝ) < 1000000*((l:ℝ)+1)^2 := by exact_mod_cast h.hi
  have b := log_le_log np hh.le
  rw [log_mul (by norm_num) (by positivity),log_pow] at b
  push_cast at *
  exact b.trans (by gcongr; linarith)

def tax : ℝ := log 1000000 + 2 * log 2 + 9

theorem load_large (h : Scale n l) : log n - tax ≤ load n l := by
  let F := fun k : ℕ => 2 * log ((k:ℝ)+1) + budget l k
  have b : F (l+1) - F 1 ≤ load n l := by
    rw [← sum_Icc_sub h.pos,load]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs,sl⟩ := mem_Icc.mp hs
    unfold F
    have a := log_step s
    have b := loss_step l hs
    have c := load_one h hs sl
    simp only [div_eq_mul_inv] at *
    linarith only [a,b,c]
  dsimp only [F] at b
  rw [Nat.cast_one,one_add_one_eq_two] at b
  unfold tax
  linarith only [b,budget_cost h.pos,width_log h]

end Remainder
