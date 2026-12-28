module
public import R.Overlap
public import R.Functional

@[expose] public section
noncomputable section
namespace Ratios
open Real
variable {d : ℕ} {r : ℝ}

def energy (r : ℝ) (x y : Word d) := -log (1-bias r x y)

theorem bias_pos (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d) (x y : Word d) :
    0 < 1-bias r x y := sub_pos.mpr ((bias_le hr hd x y).trans_lt hl)

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y - 1 + y⁻¹ * x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',div_eq_inv_mul] at h
  linarith

theorem pair_lower (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d) :
    -log (1-r) - log 2 ≤ noise r d (energy r) := by
  let a := 1-r*r
  have ha : 0 < a := by unfold a; nlinarith
  have he (x y : Word d) : (-log a + 1 - a⁻¹) + a⁻¹ * bias r x y ≤ energy r x y := by
    unfold energy
    linarith only [tangent (bias_pos hr hl hd x y) ha]
  have h := noise_mono hr hl.le he
  rw [noise_add,noise_const,noise_mul,bias_mean r r hd] at h
  have hi := inv_mul_cancel₀ ha.ne'
  have ht : log a ≤ log 2 + log (1-r) := by
    rw [← log_mul (by norm_num) (by linarith)]
    exact log_le_log ha (by unfold a; nlinarith)
  have hh : a⁻¹ * (1-r*r) = 1 := hi
  linarith only [h,ht,hh]

theorem log_upper {z r : ℝ} (hz : z ≤ r) (hl : r < 1) :
    -log (1-z) ≤ z + (1-r)⁻¹ * z^2 := by
  have ha : 0 < 1-z := by linarith
  have h := tangent one_pos ha
  rw [log_one] at h
  have he : (1-z)⁻¹ - 1 = z + (1-z)⁻¹ * z^2 := by field_simp; ring
  have hi : (1-z)⁻¹ ≤ (1-r)⁻¹ :=
    by rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg z)]

theorem ind_upper (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d) :
    noise 0 d (energy r) ≤ (1-r)⁻¹ / d := by
  have h := noise_mono le_rfl zero_le_one (fun x y : Word d =>
    log_upper (bias_le hr hd x y) hl)
  rw [noise_add, noise_mul, bias_mean 0 r hd, bias_var r hd, mul_zero,zero_add] at h
  refine h.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by exact inv_nonneg.mpr (by linarith)) (by nlinarith))
    (Nat.cast_nonneg d)

def profile (d : ℕ) (r : ℝ) : Ker (Site d) :=
  fun a b => if a.1 = false ∧ b.1 = false then energy r a.2 b.2 else 0

theorem profile_lower (hr : 0 ≤ r) (hl : r < 1) (hd : 0 < d)
    (hbig : price r * (1-r)⁻¹ ≤ (d:ℝ)) :
    -log (1-r)/2 - log 2 - 1 ≤ Φ d r (profile d r) := by
  have hdiag (x : Word d) : energy r x x = -log (1-r) := by
    rw [energy, bias, overlap_self, div_mul_cancel₀ _ (by positivity)]
  rw [phi_eval]
  simp only [profile, Bool.true_eq_false, true_and, and_false, ite_true, ite_false, hdiag,
    avg_const, noise_const, mul_zero, add_zero,sub_zero]
  have h : price r * noise 0 d (energy r) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (ind_upper hr hl hd) (price_pos r).le) ?_
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hbig
  linarith only [h,pair_lower hr hl hd]
