module
public import L.Geometry
@[expose] public section
noncomputable section
namespace Lag
open Real
open Set hiding pi

def rateA (a b : ℝ) :=
  ((cosh a - sinc b) * gap a b - (sinh a - a*sinc b)*sinh a) / gap a b ^ 2

theorem absc_deriv {a b : ℝ} (h : gap a b ≠ 0) :
    HasDerivAt (fun r => absc r b) (rateA a b) a := by
  simpa only [one_mul] using! (((hasDerivAt_sinh a).sub
    ((hasDerivAt_id' a).mul_const (sinc b))).div ((hasDerivAt_cosh a).sub_const (cos b)) h)

theorem rateA_formula (a b : ℝ) : rateA a b =
    ((1-sinc b)*(1-cos b) + (sinc b-cos b)*(cosh a-1) +
    sinc b*(a*sinh a-2*(cosh a-1))) / gap a b ^ 2 := by
  rw [rateA]
  congr 1
  unfold gap
  linear_combination cosh_sq_sub_sinh_sq a

theorem rateA_pos (a : ℝ) {b : ℝ} (h : b ∈ Ioc 0 π) : 0 < rateA a b := by
  have h₁ := sub_pos.mpr (sinc_lt h.1)
  have h₂ := sub_pos.mpr (cos_lt_sinc h)
  have h₃ := sub_nonneg.mpr (one_le_cosh a)
  have h₄ := sub_nonneg.mpr (hyper_bound a)
  have h₅ : 0 ≤ sinc b := by
    rw [sinc_of_ne_zero h.1.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1.le h.2) h.1.le
  rw [rateA_formula]
  have hp : 0 < 1-cos b := by linarith
  have hg := strip_gap_pos a h
  positivity

theorem absc_strict {b : ℝ} (h : b ∈ Ioc 0 π) :
    StrictMono (fun a => absc a b) := by
  apply strictMono_of_deriv_pos
  intro a
  rw [(absc_deriv (strip_gap_pos a h).ne').deriv]
  exact rateA_pos a h

theorem gap_lower {a b : ℝ} (ha : 0 < a) : a^2/2 < gap a b := by
  have hm : a/2 < sinh (a/2) := lt_of_not_ge fun h =>
    (sinh_le_self_iff.mp h).not_gt (half_pos ha)
  have h₂ := pow_lt_pow_left₀ hm (half_pos ha).le (by decide : 2 ≠ 0)
  have he := cosh_two_mul (a/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  unfold gap
  nlinarith [cos_le_one b,cosh_sq_sub_sinh_sq (a/2)]

theorem absc_large {p a : ℝ} (ha : 2 < a) (hp : 4 < a*(1-p)) (b : ℝ) :
    p < absc a b := by
  have h : 0 < a := by linarith
  have ht := gap_lower (b:=b) h
  have hu : 0 < 1-p := pos_of_mul_pos_right (by linarith : 0 < a*(1-p)) h.le
  have hd : (1-p) * gap a b > a + 2 := by
    nlinarith [mul_lt_mul_of_pos_left hp h,mul_lt_mul_of_pos_left ht hu]
  rw [absc,lt_div_iff₀ (by nlinarith : 0 < gap a b)]
  unfold gap at *
  linarith [cosh_sub_sinh a,exp_le_one_iff.mpr (neg_nonpos.mpr h.le),neg_one_le_cos b,
    mul_le_mul_of_nonneg_left (sinc_le_one b) h.le]

theorem far_point {p : ℝ} (hp : p ∈ Ioo (-1) 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ b, absc (-r) b < p ∧ p < absc r b := by
  have h₁ : 0 < 1-p := by linarith [hp.2]
  have h₂ : 0 < 1- -p := by linarith [hp.1]
  let r := 3 + 4/(1-p) + 4/(1- -p)
  have h : 2 < r := by
    unfold r
    linarith [div_pos (by norm_num : (0:ℝ)<4) h₁,div_pos (by norm_num : (0:ℝ)<4) h₂]
  refine ⟨r,by linarith,fun b => ?_⟩
  have ha : 4/(1-p) < r := by unfold r;linarith [div_pos (by norm_num : (0:ℝ)<4) h₂]
  have hb : 4/(1- -p) < r := by unfold r;linarith [div_pos (by norm_num : (0:ℝ)<4) h₁]
  rw [absc_neg]
  exact ⟨neg_lt.mp (absc_large h ((div_lt_iff₀ h₂).mp hb) b),
    absc_large h ((div_lt_iff₀ h₁).mp ha) b⟩
end Lag
