module
public import E.Step

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical
variable {D : Data} {k : ℕ}

def logStep (k : ℕ) := log (k+2:ℝ)-log (k+1:ℝ)

theorem log_floor (k : ℕ) : 1 ≤ ((k:ℝ)+2)*logStep k := by
  have a : 0 < (k:ℝ)+1 := by positivity
  have b : 0 < (k:ℝ)+2 := by positivity
  have c := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne'] at c
  have t := mul_le_mul_of_nonneg_left c b.le
  rw [mul_sub _ (_ / _),mul_div_cancel₀ _ b.ne'] at t
  unfold logStep
  linarith

theorem log_slope (k : ℕ) : 0 ≤ logStep k ∧ logStep k ≤ 1 := by
  have a : 0 < (k:ℝ)+1 := by positivity
  have b : 0 < (k:ℝ)+2 := by positivity
  have c := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at c
  refine ⟨sub_nonneg.mpr (log_le_log a (by linarith)),c.trans ?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ a]
  linarith [Nat.cast_nonneg (α:=ℝ) k]

def V (D : Data) (k : ℕ) := max 0 (log (D.K+1)-log (k+1:ℝ))

theorem V_nn (D : Data) (k : ℕ) : 0 ≤ D.V k := le_max_left _ _

theorem V_step (D : Data) (k : ℕ) :
    0 ≤ D.V k-D.V (k+1) ∧ D.V k-D.V (k+1) ≤ logStep k := by
  have g := (log_slope k).1
  unfold logStep at *
  rw [V,V,Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1=k+2 by ring]
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith [le_max_left 0 (log (D.K+1)-log (k+2:ℝ))]
  linarith [le_max_right 0 (log (D.K+1)-log (k+2:ℝ))]

theorem V_exact (h : (k:ℝ)+1 ≤ D.K) : D.V k - D.V (k+1) = logStep k := by
  have a := log_le_log (show 0 < (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ D.K+1 by linarith)
  have b := log_le_log (show 0 < (k:ℝ)+2 by positivity)
    (show (k:ℝ)+2 ≤ D.K+1 by linarith)
  rw [V,V,Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1=k+2 by ring,
    max_eq_right (sub_nonneg.mpr a),max_eq_right (sub_nonneg.mpr b),logStep]
  ring

def delta (D : Data) (k : ℕ) := D.e*D.l + (1+20*D.e)*logStep k + D.J*(D.V k-D.V (k+1))

theorem delta_lo (r : Ready D) (k : ℕ) :
    D.e*D.l + (1+20*D.e)*logStep k ≤ D.delta k :=
  le_add_of_nonneg_right (mul_nonneg r.Jp.le (V_step D k).1)

theorem delta_nn (r : Ready D) (k : ℕ) : 0 ≤ D.delta k := by
  have h := r.ep
  exact (add_nonneg (mul_pos r.ep r.lp).le (mul_nonneg (by positivity)
    (log_slope k).1)).trans (delta_lo r k)

theorem delta_hi (r : Ready D) (k : ℕ) : D.delta k ≤ D.J+4 := by
  have e := r.ep
  have a := (V_step D k).2.trans (log_slope k).2
  rw [delta]
  linarith only [mul_le_mul_of_nonneg_left a r.Jp.le,
    mul_le_mul_of_nonneg_left (log_slope k).2 (show 0 ≤ 1+20*D.e by positivity),
    mul_le_mul_of_nonneg_left r.low r.ep.le,r.eu]

def height (D : Data) (n : ℝ) (k : ℕ) :=
  D.e*D.l*D.N-D.l*n + D.e*D.l*(D.N-k) +
    (1+20*D.e)*(log (D.N+1)-log (k+1:ℝ)) + D.J*D.V k

def wall (D : Data) (n : ℝ) (k : ℕ) := exp (D.a * D.height n k)

theorem wall_nn (D : Data) (n : ℝ) (k : ℕ) : 0 ≤ D.wall n k := (exp_pos _).le

theorem height_shift (D : Data) (n : ℝ) (k : ℕ) :
    D.height n (k+1) = D.height n k - D.delta k := by
  rw [height,height,delta,logStep,Nat.cast_add,Nat.cast_one,
    show (k:ℝ)+1+1=k+2 by ring]
  ring

theorem height_down (D : Data) (n x : ℝ) (k : ℕ) :
    D.height (n-x) k = D.height n k + x*D.l := by
  unfold height
  ring

theorem wall_high (r : Ready D) {n : ℝ} (s : (k:ℝ) ≤ D.N) (h : n ≤ D.e*D.N) :
    1 ≤ D.wall n k := by
  have e := r.ep
  rw [wall,one_le_exp_iff,height]
  apply mul_nonneg r.ap.le
  exact add_nonneg (add_nonneg (add_nonneg (by linarith only [mul_le_mul_of_nonneg_left h r.lp.le])
    (mul_nonneg (mul_pos r.ep r.lp).le (sub_nonneg.mpr s)))
    (mul_nonneg (by positivity) (sub_nonneg.mpr
      (log_le_log (by positivity) (by linarith))))) (mul_nonneg r.Jp.le (V_nn _ _))
