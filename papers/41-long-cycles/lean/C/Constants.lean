module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section
noncomputable section
namespace LongCycles
open Real Finset

def K (p : ℕ) := (cos (π / (2 * p)) ^ p) ^ 2

theorem quarter_bound : exp (1/4) ≤ 1.285 := by
  have h := exp_bound (x := 1/4) (by norm_num) (n := 4) (by decide)
  norm_num [sum_range_succ,Nat.factorial,abs_le] at h
  linarith

theorem K_lower {p : ℕ} (hp : 7 ≤ p) (ho : Odd p) : 0.698 ≤ K p := by
  have h : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by linarith
  have hx : π / (2 * p) ≤ (11/7) / p := by
    rw [div_le_div_iff₀ (by positivity) hp']
    nlinarith [mul_le_mul_of_nonneg_right (show π ≤ 22/7 by linarith [pi_lt_d4]) hp'.le]
  have hc : 1 - 121/98 / (p:ℝ)^2 ≤ cos (π / (2 * p)) := by
    apply le_trans _ one_sub_sq_div_two_le_cos
    have := pow_le_pow_left₀ (by positivity) hx 2
    rw [div_pow (11/7:ℝ)] at this
    simp only [div_eq_mul_inv] at this ⊢; linarith
  have hh : 121/98 / (p:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hl : 0 ≤ 1 - 121/98 / (p:ℝ)^2 := by linarith
  unfold K
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg hl p) (pow_le_pow_left₀ hl hc p) 2)
  by_cases he : p = 7
  · subst p
    norm_num
  have hp9 : (9:ℝ) ≤ p := by
    exact_mod_cast (show 9 ≤ p by obtain ⟨k,hk⟩ := ho; omega)
  have he' : 0.85 ≤ (1 - 121/98 / (p:ℝ)^2)^p := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) p)
    field_simp
    nlinarith
  nlinarith

theorem K_formula (p : ℕ) : 2^p * K p = (1+cos (π / p))^p := by
  have he : 2 * cos (π / (2 * p))^2 = 1 + cos (π / p) := by
    have ht := cos_two_mul (π/(2*p))
    rw [show 2*(π/(2*p)) = π/p by ring] at ht
    linarith
  rw [← he,mul_pow,K,← pow_mul,← pow_mul,mul_comm (2:ℕ)]

theorem poly_bound {t : ℝ} (hl : 1/3 ≤ t) (hu : t < 1) :
    7*(1+t^2)^2 ≤ 0.698*(1+0.87*t)^2*(7+5*t^2) := by
  let x := t-1/3
  have ha : 0 ≤ x := by unfold x; linarith
  have hb : x ≤ 2/3 := by unfold x; linarith
  have h2 : x^2 ≤ 2/3*x := by nlinarith
  have h4 : x^4 ≤ 8/27*x := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg x) h2 2]
  rw [show t = x+1/3 by unfold x; ring]
  linarith only [h2,h4,ha,pow_nonneg ha 3]

theorem high {t u M : ℝ} (ht : 1/3 ≤ t) (ht' : t < 1)
    (hu : 0 ≤ u) (he : u*(1-t^2) = t^2) (hm : 0 ≤ M)
    (hc : (7+12*u)*(1-M^2) ≤ 2) :
    (1+2*u)*((1-t*M)/(1+t*M)) ≤ 0.698 := by
  have h0 : 0 ≤ t := by linarith
  have h1 : 0 < 1-t^2 := by nlinarith
  have h2 : (7+5*t^2)*(1-M^2) ≤ 2*(1-t^2) := by
    have h := mul_le_mul_of_nonneg_right hc h1.le
    rwa [mul_right_comm,show (7+12*u)*(1-t^2) = 7+5*t^2 by linarith only [he]] at h
  have h3 : 0.87 ≤ M := by
    have hl : (1/3:ℝ)^2 ≤ t^2 := by nlinarith
    by_contra! ha
    have hk : 1-0.87^2 ≤ 1-M^2 := by nlinarith
    nlinarith [mul_le_mul (by linarith : 7+5*(1/3:ℝ)^2 ≤ 7+5*t^2) hk (by norm_num) (by positivity)]
  have h4 : (1+2*u)*(1-t*M)*(1+t*M) = (1+t^2)*(1+u*(1-M^2)) := by
    linarith only [he,congrArg (fun a => a*M^2) he]
  have h5 : (1+u*(1-M^2))*(7+5*t^2) ≤ 7*(1+t^2) := by
    linarith only [mul_le_mul_of_nonneg_left h2 hu,he]
  have h6 := poly_bound ht ht'
  have h7 := pow_le_pow_left₀ (by positivity) (show 1+0.87*t ≤ 1+t*M by nlinarith) 2
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+t*M by positivity)
  rw [h4]
  apply le_of_mul_le_mul_right _ (show 0 < 7+5*t^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1+t^2),h6,
    mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ 7+5*t^2)]
