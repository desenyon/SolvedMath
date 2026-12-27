module
public import L.Divided
@[expose] public section
noncomputable section
namespace Lag.Divided
open Complex Layers Set

def cv (u x : ℝ) := solve u 0 0 x 1 0
def sv (u x : ℝ) := solve u 0 0 x 0 1
def dc (u x : ℝ) := (cv u x).2.1
def ds (u x : ℝ) := (sv u x).2.1
def sine (u x : ℝ) := (sv u x).1
def alpha (u x : ℝ) := ds u x / dc u x
def beta (u x : ℝ) := sine u x / dc u x

theorem low (u : ℝ) {b : ℝ} (hb : 0 < b) :
    (cv u (b^2)).1 = Real.cos b ∧ sine u (b^2) = Real.sinc b := by
  have he : (0:ℂ) = ((b:ℂ)*I)^2+↑(b^2:ℝ) := by rw [mul_pow,I_sq,ofReal_pow];ring
  have h₁ := as_formula u 0 0 _ 1 0 he (Or.inl rfl)
  have h₂ := as_formula u 0 0 _ 0 1 he (Or.inl rfl)
  have hn := ofReal_ne_zero.mpr hb.ne'
  have hg : kernelZ (b*I) = ↑(Real.sinc b) := by
    rw [kernelZ_eq (mul_ne_zero hn I_ne_zero),sinh_mul_I,Real.sinc_of_ne_zero hb.ne',
      ofReal_div,ofReal_sin,mul_div_mul_right _ _ I_ne_zero]
  constructor
  · apply ofReal_injective
    simpa [cv,read,cosh_mul_I] using h₁
  apply ofReal_injective
  simpa [sine,sv,hg,read] using h₂

theorem high (a x : ℝ) :
    (cv (a^2) x).1 + (a^2+x)*dc (a^2) x = Real.cosh a ∧
    a*(sine (a^2) x + (a^2+x)*ds (a^2) x) = Real.sinh a := by
  have he : (↑(a^2+x):ℂ) = (a:ℂ)^2 + x := by push_cast;rfl
  have hd : (a:ℂ)^2 = ↑(a^2:ℝ)+I*(0:ℝ)*(0:ℝ) := by simp
  have h₁ := as_formula (a^2) 0 0 x 1 0 he (Or.inr hd)
  have h₂ := congrArg (fun v => (a:ℂ)*v) (as_formula (a^2) 0 0 x 0 1 he (Or.inr hd))
  constructor
  · apply ofReal_injective
    simpa [cv,dc,read] using h₁
  apply ofReal_injective
  simpa [sine,sv,ds,read,kernelZ_sinh] using h₂

variable (a : ℝ) {b : ℝ} (hb : b ∈ Ioo 0 Real.pi)
include hb

theorem gap_dc : gap a b = (a^2+b^2)*dc (a^2) (b^2) := by
  have e := (high a (b^2)).1
  rw [(low _ hb.1).1] at e
  rw [gap,←e,add_sub_cancel_left]

theorem dc_pos : 0 < dc (a^2) (b^2) := by
  have h := strip_gap_pos a (Ioo_subset_Ioc_self hb)
  rw [gap_dc a hb] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem absc_alpha : absc a b = a * alpha (a^2) (b^2) := by
  have e := (high a (b^2)).2
  rw [(low _ hb.1).2] at e
  have hd := dc_pos a hb
  have hp : 0 < a^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb.1)
  rw [absc,gap_dc a hb,←e,alpha]
  field_simp;ring

theorem cap_beta : cap a b = 2 * beta (a^2) (b^2) := by
  have hd := dc_pos a hb
  have hp : 0 < a^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb.1)
  rw [cap,gap_dc a hb,beta,(low _ hb.1).2]
  field_simp
end Lag.Divided
