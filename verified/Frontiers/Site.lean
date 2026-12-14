import Frontiers.ChordSeries
/-! A uniform one-site bound in the binary case. The radial penalty
absorbs the displacement of the center from the unit circle. -/
noncomputable section
namespace Ice
open Torus Real MeasureTheory AddCircle
open scoped ComplexConjugate

def site (p : ℝ) (z : ℂ) := ∫ x : T, exp (-p * ‖unitZ x - z‖^2 / 8)
def price (p : ℝ) := gaussian p * exp (2048 / (1+p))

lemma price_pos {p : ℝ} (hp : 0 < p) : 0 < price p := by unfold price gaussian;positivity
lemma price_sq {p : ℝ} (hp : 0 < p) :
    price p ^ 2 = 2/(π*p) * exp (4096/(1+p)) := by
  rw [price,mul_pow,gaussian,sq_sqrt (by positivity),sq (exp _),← exp_add,← add_div]
  norm_num

lemma radial {p r : ℝ} (hp : 1 ≤ p) (hr : 1/2 ≤ r) :
    exp (-(p * (r-1)^2 / 4)) * ((1+6/(p*r/2))/r) ≤ exp (4096/(1+p)) := by
  have pp : 0 < p := by linarith
  have rp : 0 < r := by linarith
  have s : 0 < 1 + 6/(p*r/2) := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),log_exp,log_exp,log_div s.ne' rp.ne']
  have h := log_le_sub_one_of_pos s
  have b : 6/(p*r/2) ≤ 24/p := by
    rw [div_le_div_iff₀ (by positivity) pp];nlinarith
  have f : 1/r - 1 ≤ p*(r-1)^2/4 + 4/p := by
    by_cases z : 1 ≤ r
    · have t := (div_le_one rp).mpr z
      exact (sub_nonpos.mpr t).trans (by positivity)
    have m : 1/r ≤ 1 + 2*(1-r) := by rw [div_le_iff₀ rp];nlinarith
    have l : 2*(1-r) ≤ p*(r-1)^2/4 + 4/p := by
      rw [← sub_le_iff_le_add',le_div_iff₀ pp]
      nlinarith only [sq_nonneg (p*(1-r)-4)]
    linarith
  have e : 28/p ≤ 4096/(1+p) := by
    rw [div_le_div_iff₀ pp (by positivity)];linarith
  have k := one_sub_inv_le_log_of_pos rp
  rw [← one_div] at k
  rw [show (28:ℝ)/p = 24/p + 4/p by ring] at e
  linarith

lemma center_identity (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r : ℝ) :
    ‖u - r*v‖^2 = (r-1)^2 + r * (4 - ‖u + v‖^2) := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    hu,hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,hv,mul_one,sq_abs,
    map_mul,Complex.conj_ofReal,mul_left_comm u (r:ℂ),Complex.re_ofReal_mul]
  ring

lemma near_site {p : ℝ} (hp : 1 ≤ p) (z : ℂ) (hz : 1/2 ≤ ‖z‖) :
    site p z ≤ price p := by
  let r := ‖z‖
  have rp : 0 < r := by unfold r;linarith
  have pp : 0 < p := by linarith
  let v : ℂ := z / r
  have hv : ‖v‖ = 1 := by
    unfold v;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp];exact div_self rp.ne'
  have vz : (r : ℂ) * v = z := mul_div_cancel₀ _ (by exact_mod_cast rp.ne' : (r : ℂ) ≠ 0)
  let a := p*r/2
  have ap : 0 < a := by unfold a;positivity
  have t (x : T) : -p * ‖unitZ x - z‖^2 / 8 = -p*(r-1)^2/8 + a * (chord v x - 1) := by
    have m := center_identity _ v (unit_norm x) hv r
    rw [vz] at m
    rw [m];unfold chord a;ring
  have e : site p z = exp (-p*(r-1)^2/8) * J v a := by
    unfold site J;simp_rw [t,exp_add,integral_const_mul]
  apply le_of_sq_le_sq _ (price_pos pp).le
  rw [e,mul_pow,price_sq pp,sq (exp _),← exp_add,
    show -p*(r-1)^2/8 + -p*(r-1)^2/8 = -(p*(r-1)^2/4) by ring]
  have q := (le_div_iff₀ pi_pos).mpr (by rw [mul_comm];exact chord_bound ap hv :
    J v a^2 * π ≤ 1/a + 6/a^2)
  refine (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ exp (-(p*(r-1)^2/4)))).trans ?_
  refine le_trans (b:=2/(π*p) * (exp (-(p*(r-1)^2/4))*((1+6/(p*r/2))/r))) ?_
    (mul_le_mul_of_nonneg_left (radial hp hz) (by positivity))
  apply le_of_eq;unfold a;field_simp;ring

lemma circle_mass : volume.real (Set.univ : Set T) = 1 := by
  rw [volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul,measureReal_univ_eq_one]

lemma site_crude (p : ℝ) (z : ℂ) (b : ℝ)
    (h : ∀ x : T, -p * ‖unitZ x - z‖^2 / 8 ≤ b) : site p z ≤ exp b := by
  calc
    _ ≤ ∫ _x : T, exp b := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) (integrable_const _)
      (Filter.Eventually.of_forall fun x => exp_le_exp.mpr (h x))
    _ = _ := by rw [integral_const,circle_mass,one_smul]

lemma small_pi : π ≤ 4 := by
  have h := Wallis.le_W 0
  norm_num [Wallis.W] at h;linarith

theorem one_site (p : ℝ) (hp : 0 < p) (z : ℂ) : site p z ≤ price p := by
  by_cases h : 1 ≤ p
  · by_cases g : 1/2 ≤ ‖z‖
    · exact near_site h z g
    refine (site_crude p z (-p/32) ?_).trans ?_
    · intro x
      have a := norm_sub_norm_le (unitZ x) z
      rw [unit_norm] at a
      have b : 1/4 ≤ ‖unitZ x-z‖^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left b hp.le]
    apply le_of_sq_le_sq _ (price_pos hp).le
    rw [price_sq hp,sq (exp _),← exp_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
        ← le_div_iff₀' (exp_pos _),mul_div_assoc,← exp_sub]
    have f : 2*p ≤ (p/32)^2 * (4096/(1+p)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)];nlinarith
    have u : (p/32)^2 ≤ exp (p/16) := by
      rw [show p/16 = p/32 + p/32 by ring,exp_add,← sq]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (p/32)]) _
    have b := f.trans (mul_le_mul u
      (show 4096/(1+p) ≤ exp (4096/(1+p)) by linarith [add_one_le_exp (4096/(1+p))]) (by positivity) (by positivity))
    rw [← exp_add] at b
    rw [show 4096/(1+p) - (-p/32 + -p/32) = p/16 + 4096/(1+p) by ring]
    nlinarith [mul_le_mul_of_nonneg_right small_pi hp.le]
  refine (site_crude p z 0 (fun x => div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sq_nonneg _)) (by norm_num))).trans ?_
  apply le_of_sq_le_sq _ (price_pos hp).le
  rw [exp_zero,one_pow,price_sq hp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have b : 1 ≤ 4096/(1+p) := by rw [le_div_iff₀ (by positivity)];linarith
  nlinarith [add_one_le_exp (4096/(1+p)),mul_le_mul_of_nonneg_right small_pi hp.le]
end Ice
