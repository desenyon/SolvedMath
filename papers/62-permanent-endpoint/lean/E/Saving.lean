module
public import E.Jump

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

def saving (D : Data) (s : ℝ) := 16*D.a*D.l/s
def leak (D : Data) (n : ℝ) := D.l/(D.l*n)^2

theorem Room.leak_pos (z : Room D n) (r : Ready D) : 0 < D.leak n :=
  div_pos r.lp (sq_pos_of_pos (r.Cp.trans_le z.thick))

theorem Room.leak_floor (z : Room D n) (r : Ready D) : D.l^2 ≤ D.leak n := by
  have q := r.Cp.trans_le z.thick
  rw [leak,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (z.slow r) r.lp.le,r.lp]

theorem small_saving (r : Ready D) (sp : 1 ≤ s) (su : s ≤ 1000) :
    D.a*D.l + D.saving s ≤ D.c*D.l*s*D.gain s := by
  have q : 0 < s := by linarith
  have b : √s ≤ 40 := by nlinarith [sq_sqrt q.le]
  have u : 1/400 ≤ 1/(10*√s) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have p := r.lp
  have g := r.ap
  have w : D.saving s ≤ 16*D.a*D.l := div_le_self (by positivity) sp
  rw [gain,mul_assoc (D.c*D.l),mul_div_cancel₀ _ q.ne']
  have a := mul_le_mul_of_nonneg_left u (mul_pos r.cp p).le
  linarith only [a,w,mul_le_mul_of_nonneg_right r.au p.le,mul_pos (mul_pos r.cp p) g,mul_pos g p]

theorem ordinary_saving (r : Ready D) (z : Room D n) (u : 1000 < s) :
    D.a*(D.l-2/n)+D.saving s ≤
      D.l*s*level (D.l*n) s*D.gain s + D.leak n := by
  have p := r.lp
  have q : 0 < s := by linarith
  have np := z.np r
  have f := (Rate.level_range (by linarith [z.lower r] : 1000 ≤ D.l*n) u).1
  have g : 1/s ≤ 1/√s := one_div_le_one_div_of_le (sqrt_pos.mpr q)
    (by nlinarith [sq_sqrt q.le])
  have a : 1/2 * (1/10/√s) ≤ level (D.l*n) s * (1/10/√s) :=
    mul_le_mul_of_nonneg_right f (by positivity)
  have b := mul_le_mul_of_nonneg_right r.al (show 0 ≤ 1/√s by positivity)
  have d := mul_le_mul_of_nonneg_right g r.ap.le
  have k : D.a*(1-2/(D.l*n)) + 16*D.a/s ≤
      level (D.l*n) s*(D.a+1/(10*√s)) + 1/(D.l*n)^2 := by
    have h := mul_le_mul_of_nonneg_right r.al (show 0 ≤ 1/(D.l*n)^2 by positivity)
    rw [show 1/(10*√s) = (1:ℝ)/10/√s by ring]
    rw [mul_add]
    rw [show level (D.l*n) s*D.a = (1-2/(D.l*n)-1000/(D.l*n)^2-4/√s)*D.a from rfl]
    simp only [div_eq_mul_inv] at b d h ⊢
    unfold level at a
    simp only [div_eq_mul_inv] at a
    unfold level
    simp only [div_eq_mul_inv]
    linarith only [a,b,d,h,inv_pos.mpr (sqrt_pos.mpr q),inv_nonneg.mpr (sq_nonneg (D.l*n))]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left k p.le) ?_)
  · exact le_of_eq (by unfold saving; field_simp)
  exact le_of_eq (by unfold gain leak;field_simp)

theorem late_saving (r : Ready D) (sp : 1 ≤ s) {W : ℝ} (p : 0 < W) :
    D.a*D.l + D.saving s ≤ D.l*s*(100/W)*(W/4 * D.gain s) := by
  have q : 0 < s := by linarith
  have t := r.ap
  have l := r.lp
  have w : D.saving s ≤ 16*D.a*D.l := div_le_self (by positivity) sp
  have e : D.l*s*(100/W)*(W/4 * D.gain s) = 25*D.l*(D.a+1/(10*√s)) := by
    unfold gain
    field_simp
    norm_num
  rw [e]
  linarith only [w,mul_pos t l,show 0 ≤ D.l*(1/(10*√s)) by positivity]

theorem odds (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (u : 1000 < s) :
    1-D.stayAt n s = D.stayAt n s * (D.l*s*speed (D.l*n) s (D.root n s)) := by
  have g := (z.rate r sp).speed_min u
  have p := r.lp
  have q : 0 < s := by linarith
  have a : 0 < speed (D.l*n) s (D.root n s) := by linarith
  rw [stayAt,stay,ite_eq_right (not_le.mpr u)]
  field_simp
  ring

theorem early_balance (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (w : 2 < D.root n s) :
    D.stayAt n s * (D.a*(D.l-2/n) + D.saving s) ≤
      (1-D.stayAt n s)*D.gain s + D.leak n := by
  obtain ⟨a,b⟩ : 0 ≤ D.stayAt n s ∧ D.stayAt n s ≤ 1 := (z.rate r sp).range
  have y := z.leak_pos r
  have p := z.np r
  rcases le_or_gt s 1000 with h|h
  · have e : 1-D.stayAt n s = D.c*D.l*s := by rw [stayAt,stay,ite_eq_left h];ring
    rw [e]
    have g := r.ap
    have q := r.lp
    have t : 0 < s := by linarith
    have u : 0 < D.saving s := by unfold saving;positivity
    linarith only [small_saving r sp h,y,
      mul_le_mul_of_nonneg_right b (add_pos (mul_pos g q) u).le,
      mul_nonneg a (mul_nonneg g.le (by positivity : 0 ≤ 2/n))]
  rw [odds r z sp h,speed,ite_eq_right (not_le.mpr w)]
  linarith only [mul_le_mul_of_nonneg_left (ordinary_saving r z h) a,
    mul_le_mul_of_nonneg_right b y.le]

theorem late_balance (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (w : D.root n s ≤ 2) :
    D.stayAt n s * (D.a*D.l + D.saving s) ≤
      (1-D.stayAt n s)*(D.root n s/4*D.gain s) + D.leak n := by
  have a := z.rate r sp
  have b := r.kp.trans_lt (lt_of_not_ge (fun h => not_le.mpr (a.early h) w))
  rw [odds r z sp b,speed,ite_eq_left w]
  exact le_add_of_le_of_nonneg (by
    rw [mul_assoc (D.stayAt n s)]
    exact mul_le_mul_of_nonneg_left (late_saving r sp a.wp) a.range.1) (z.leak_pos r).le
