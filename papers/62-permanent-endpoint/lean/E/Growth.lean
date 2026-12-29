module
public import E.Shift

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

def gain (D : Data) (s : ℝ) := (D.a+1/(10*√s))/s

theorem gain_range (r : Ready D) (sp : 1 ≤ s) :
    0 < D.gain s ∧ D.gain s ≤ 1/2/s := by
  have p : 0 < s := by linarith
  have h : 1 ≤ √s := by rw [le_sqrt (by norm_num) p.le];linarith
  have ap := r.ap
  rw [gain]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ p.le⟩
  have b : 1/(10*√s) ≤ 1/10 := by rw [div_le_iff₀ (by positivity)];linarith
  linarith [r.al]

theorem advance_step (r : Ready D) (p : 0 < n) (sp : 1 ≤ s) :
    D.gain s + 2*(D.gain s)^2 ≤ D.height n s - D.height n (s+1) := by
  have q : 0 < s := by linarith
  have y := sqrt_pos.mpr q
  have b : √s ≤ s := by nlinarith [sq_sqrt q.le]
  have h := log_tangent q (show 0 < s+1 by positivity)
  rw [show s-(s+1) = -1 by ring,neg_div] at h
  have v : 1/s - 1/(s+1) ≤ 1/(s*√s) := by field_simp; linarith
  have u : (1/2/s)^2 ≤ 1/(s*√s) := by field_simp;linarith
  obtain ⟨gp,gu⟩ := gain_range r sp
  have d := (pow_le_pow_left₀ gp.le gu 2).trans u
  have a := mul_le_mul_of_nonneg_left h r.ap.le
  have e := mul_le_mul_of_nonneg_left v r.ap.le
  have f := mul_le_mul_of_nonneg_right r.al (show 0 ≤ 1/(s*√s) by positivity)
  have w := (root_step sp).1
  rw [height,height,log_ratio r p q,log_ratio r p (by positivity),bare,bare]
  have k : D.gain s = D.a/s+1/(s*√s)/10 := by rw [gain];field_simp
  have j : 1/(4*s*√s) = 1/(s*√s)/4 := by field_simp
  rw [j] at w
  simp only [div_eq_mul_inv] at k a e
  simp only [div_eq_mul_inv] at f w d ⊢
  linarith only [k,a,e,f,w,d,sq_nonneg (D.gain s)]

theorem advance (r : Ready D) (p : 0 < n) (sp : 1 ≤ s) :
    exp (D.height n (s+1)) ≤ (1-D.gain s)*exp (D.height n s) := by
  obtain ⟨gp,gu⟩ := gain_range r sp
  have h : D.gain s ≤ 1/2 := gu.trans (div_le_self (by norm_num) sp)
  have u := advance_step r p sp
  rw [← div_le_iff₀ (exp_pos _),← exp_sub,← neg_sub,exp_neg,← one_div,
    div_le_iff₀ (exp_pos _)]
  have g := mul_le_mul_of_nonneg_left ((add_le_add_left u 1).trans (add_one_le_exp _))
    (show 0 ≤ 1-D.gain s by linarith)
  linarith only [g,mul_le_mul_of_nonneg_right h (sq_nonneg (D.gain s))]

theorem same_early (r : Ready D) (p : 0 < n) (sp : 1 ≤ s) (w : 2 < D.root n s) :
    D.wall n (s+1) ≤ (1-D.gain s)*D.wall n s := by
  have q : 0 < s := by linarith
  have b := bonus r p q w
  have d : 1 ≤ D.ratio n (s+1) := by
    rw [ratio,lt_div_iff₀ (mul_pos r.Np q)] at b
    rw [ratio,le_div_iff₀ (mul_pos r.Np (by linarith))]
    linarith only [b,mul_le_mul_of_nonneg_left sp r.Np.le,r.Np]
  rw [wall_early r d,wall_early r (by linarith only [b] : 1 ≤ D.ratio n s)]
  exact advance r p sp

theorem same_weak (r : Ready D) (p : 0 < n) (sp : 1 ≤ s) :
    D.wall n (s+1) ≤ D.wall n s - D.gain s * exp (D.height n s)/2 := by
  have a := advance r p sp
  have u := mul_pos (gain_range r sp).1 (exp_pos (D.height n s))
  have b : exp (D.bare n (s+1)) ≤ exp (D.bare n s) := by
    rw [exp_le_exp,bare,bare]
    have x : 0 < s := by linarith
    gcongr
    linarith
  have t : exp (D.height n s) ≤ D.wall n s := le_max_left _ _
  have d : (exp (D.height n s)+exp (D.bare n s))/2 ≤ D.wall n s := le_max_right _ _
  exact max_le (by linarith only [t,a,u]) (by linarith only [a,b,d])

theorem same_late (r : Ready D) (p : 0 < n) (sp : 1 ≤ s) (w : D.root n s ≤ 2) :
    D.wall n (s+1) ≤ (1-D.root n s/4 * D.gain s)*D.wall n s := by
  have q : 0 < s := by linarith
  linarith only [same_weak r p sp,
    mul_le_mul_of_nonneg_left (wall_late r p q w) (gain_range r sp).1.le]
