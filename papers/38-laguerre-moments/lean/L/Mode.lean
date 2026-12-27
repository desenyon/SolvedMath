module
public import L.Transform
public import L.Drift

@[expose] public section
noncomputable section
namespace Lag
open Real MeasureTheory Set

def wave (d : ℝ) (k : ℕ) (t : ℝ) := exp (d*t) * laguerre k (-(2*d*t))
def freq (d : ℝ) (k : ℕ) := (2*k+1)*d
def mode (m : ℕ) (d a y : ℝ) (k : ℕ) (t : ℝ) :=
  exp (-(a*t)) * wave d k t ^ m * bes (freq d k * y * t)
def mix (m : ℕ) (d a y : ℝ) (k : ℕ) := ∫ t in Ioi 0, mode m d a y k t

theorem lift_exp {f : ℕ → ℝ} (hf : Admissible f) (d y : ℝ) {c : ℝ} (hc : 0 < c) :
    Admissible (fun k => c⁻¹ * (exp (freq d k * y / c) * f k)) := by
  convert (hf.scale (exp (2*(d*y/c))) (by positivity)).scalar
    (c⁻¹ * exp (d*y/c)) (by positivity) using 1
  ext k
  rw [←exp_nat_mul,show freq d k * y / c = d*y/c + k*(2*(d*y/c)) by unfold freq; ring,exp_add]
  ring

theorem mix_zero (d y : ℝ) {a : ℝ} (ha : 0 < a) : Admissible (mix 0 d a y) := by
  convert lift_exp (atom_good 1 zero_le_one) d y ha using 1
  ext k
  simp [mix,mode,plain_scaled _ ha,atom]

theorem pair_pos {a d : ℝ} (hd : d^2=1) (ha : 1 < a) :
    0 < a-d ∧ 0 < a+d := by constructor <;> nlinarith [sq_nonneg (d-1),sq_nonneg (d+1)]

theorem mix_one {d y a : ℝ} (hd : d^2=1) (ha : 1 < a) (hy : 0 ≤ y) :
    Admissible (mix 1 d a y) := by
  obtain ⟨hc,hb⟩ := pair_pos hd ha
  have he : 1+2*d/(a-d) = (a+d)/(a-d) := by field_simp;ring
  have hr : 0 < 1+2*d/(a-d) := he.symm ▸ div_pos hb hc
  have hx : 0 < a^2-1 := by nlinarith
  have h := lift_exp ((drift_good (show 0 ≤ 2*y/(a^2-1) by positivity)).scale _ hr.le) d y hc
  convert h using 1
  ext k
  have e (t : ℝ) : mode 1 d a y k t =
      exp (-((a-d)*t)) * laguerre k (-(2*d*t)) * bes (freq d k * y * t) := by
    rw [mode,wave,pow_one,←mul_assoc,←exp_add,show -(a*t)+d*t = -((a-d)*t) by ring]
  unfold mix
  simp_rw [e]
  rw [transform_scaled k _ _ hc hr,drift]
  have ee : freq d k * y / (a-d) * (2*d/(a-d)) / (1+2*d/(a-d)) =
      (2*k+1) * (2*y/(a^2-1)) := by
    rw [he,show a^2-1=(a+d)*(a-d) by nlinarith,freq]
    field_simp
    ring_nf
    rw [hd]
    ring
  rw [ee]
end Lag
