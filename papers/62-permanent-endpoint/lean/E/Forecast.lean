module
public import E.Clock

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n m s b : ℝ}

def transfer (n s : ℝ) := if s ≤ 3 then 0 else 16/n
def fee (n s : ℝ) := if s ≤ 3 then 1/n else 0

def left (D : Data) (n m s b : ℝ) :=
  D.main (n-1) m s + b + 204*D.leak n
def right (D : Data) (n m s b : ℝ) :=
  D.main (n-1) m s + b + 32*D.l
def next (D : Data) (n m s b : ℝ) := D.main n m (s+1) + b
def back (D : Data) (n m s b : ℝ) := D.main (n-3) m (s-2) + b + 21/(D.l*n)

def forecast (D : Data) (n m s b : ℝ) :=
  D.A n s * D.left n m s b + D.mist n * D.right n m s b +
  (D.Bstep n s-transfer n s)*D.next n m s b + transfer n s * D.back n m s b +
  fee n s + (D.u+D.t) + 48/n^2

theorem raw_transfer (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (k : s ≤ 3 ∨ 4 ≤ s)
    (h : D.wall n s ≤ 1) :
    transfer n s * (D.wall (n-3) (s-2)-D.wall n (s+1)) + fee n s ≤
      D.reserve n s + 11000*exp 200*D.leak n := by
  rcases k with a|a
  · rw [transfer,fee,ite_eq_left a,ite_eq_left a,zero_mul,zero_add]
    have := z.leak_pos r
    exact le_add_of_le_of_nonneg (near_paid r z sp a) (by positivity)
  have u : ¬ s ≤ 3 := by linarith
  rw [transfer,fee,ite_eq_right u,ite_eq_right u,_root_.add_zero]
  exact triple_paid r z a h

theorem transfer_range (z : 0 < n) (s : ℝ) :
    0 ≤ transfer n s ∧ transfer n s ≤ 16/n := by
  rw [transfer]
  split <;> constructor <;> first | exact le_rfl | positivity

theorem move_cost (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    D.A n s * (204*D.leak n) + D.mist n*(32*D.l) +
      transfer n s * (21/(D.l*n)) + 48/n^2 ≤ 990*D.leak n := by
  have p := z.np r
  have y := z.leak_pos r
  have a := mul_le_mul_of_nonneg_right (A_range r z sp).2 y.le
  have b : D.mist n * D.l = D.leak n := by rw [mist,leak];ring
  have d := mul_le_mul_of_nonneg_right (transfer_range p s).2
    (one_div_pos.mpr (r.Cp.trans_le z.thick)).le
  have f : 1/n^2 ≤ D.leak n := by rw [leak];have := r.lp;field_simp;linarith [r.small]
  have g := z.leak_eq r
  simp only [div_eq_mul_inv] at d g f ⊢
  linarith only [a,b,d,f,g,y]

theorem forecast_le (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (k : s ≤ 3 ∨ 4 ≤ s)
    (p : 0 ≤ m) (q : m+1 ≤ n) (h : D.wall n s ≤ 1) (b : ℝ) :
    D.forecast n m s b ≤ D.main n (m+1) s + b := by
  have np := z.floor r
  have a := mul_le_mul_of_nonneg_left
    (show D.fund (n-1) m ≤ D.fund n m from add_le_add_left
      (clock_mono r (by linarith) (by linarith)) _)
    (add_nonneg (A_range r z sp).1 (mist_range r z).1)
  have d := mul_le_mul_of_nonneg_left
    (show D.fund (n-3) m ≤ D.fund n m from add_le_add_left
      (clock_mono r (by linarith) (by linarith)) _)
    (transfer_range (z.np r) s).1
  have u := congrArg (fun x => x*(D.fund n m + b)) (total_prob D n s)
  unfold forecast left right next back main
  linarith only [a,d,u,clock_step r z p q,move_cost r z sp,raw_transfer r z sp k h,
    mix_drift r z sp h,z.leak_pos r]
