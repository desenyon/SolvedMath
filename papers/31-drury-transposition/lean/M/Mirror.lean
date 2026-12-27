module
public import M.Circle
public import M.Cap

@[expose] public section
noncomputable section
namespace Transposition
open Real MeasureTheory Finset Modulus
open scoped ComplexConjugate

def mirror (r : ℝ) (b w : ℂ) : ℂ :=
  if ‖b‖^2 ≤ r^2 then ((r : ℂ)^2 + conj b*w)/r else b+w

theorem mirror_diff (r : ℝ) (b : ℂ) : Differentiable ℂ (mirror r b) := by
  unfold mirror
  by_cases h : ‖b‖^2 ≤ r^2 <;> simp [h] <;> fun_prop

theorem mirror_edge {r : ℝ} (hr : 0 < r) (b w : ℂ) (hw : ‖w‖ = r) :
    ‖mirror r b w‖ = ‖b+w‖ := by
  unfold mirror
  split
  · have e : (r:ℂ)^2 + conj b*w = conj (b+w)*w := by
      rw [map_add,add_mul,mul_comm (conj w),Complex.mul_conj,← Complex.sq_norm,hw,
        Complex.ofReal_pow,add_comm]
    rw [e,norm_div,norm_mul,Complex.norm_conj,hw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,mul_div_cancel_right₀ _ hr.ne']
  · rfl

theorem mirror_center {r : ℝ} (hr : 0 < r) (b : ℂ) (hb : 0 < ‖b‖^2) :
    ‖mirror r b 0‖^2 = ‖b‖^2 * exp (bump (r^2) (‖b‖^2)) := by
  unfold mirror
  split
  next h =>
    rw [mul_zero,add_zero,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,bump_lo hb h,exp_log (by positivity)]
    have : 0 < ‖b‖ := by nlinarith [norm_nonneg b]
    field_simp
  next h => rw [add_zero,bump_hi hb (le_of_not_ge h),exp_zero,mul_one]

theorem translate_bell {z w : ℂ} {t : ℝ} (hw : ‖w‖^2 = t) :
    bell z * ‖Complex.exp (-(w*conj z))‖^2 = exp t * bell (z+w) := by
  rw [bell,bell,Complex.norm_exp,Complex.neg_re,sq (exp _),div_mul_eq_mul_div,
    ←exp_add,←exp_add,←mul_div_assoc,←exp_add,←hw]
  congr 2
  rw [add_comm z w,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add]
  ring

variable {I : Type} [Fintype I]
def roots (a : I → ℂ) (z : ℂ) : ℂ := ∏ i, (z-a i)
def gaps (a : I → ℂ) (z : ℂ) (i : I) : ℝ := ‖z-a i‖^2
def mass (p : ℂ → ℂ) (z : ℂ) : ℝ := bell z * ‖p z‖^2

theorem mirror_bound (a : I → ℂ) {z : ℂ} (hd : ∀ i, 0 < gaps a z i)
    {t : ℝ} (ht : 0 < t) :
    mass (roots a) z * exp (jumps t (gaps a z)) ≤ exp t * orbit (mass (roots a)) √t z := by
  let r := √t
  have hr : 0 < r := sqrt_pos.mpr ht
  have e : r^2 = t := sq_sqrt ht.le
  let F := fun w : ℂ => Complex.exp (-(w*conj z)) * ∏ i, mirror r (z-a i) w
  have diff : Differentiable ℂ F := by
    apply Differentiable.mul
    · fun_prop
    · exact Differentiable.fun_finsetProd (fun i _ => mirror_diff _ _)
  have hc : ‖F 0‖^2 = ‖roots a z‖^2 * exp (jumps t (gaps a z)) := by
    simp only [F,zero_mul,neg_zero,Complex.exp_zero,one_mul,roots,norm_prod,
      ←prod_pow,jumps,exp_sum,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [mirror_center hr _ (hd i),e]
    rfl
  have he (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) |r|) :
      bell z * ‖F w‖^2 = exp t * mass (roots a) (z+w) := by
    have hw' : ‖w‖ = r := by simpa [Metric.mem_sphere,abs_of_pos hr] using hw
    simp only [F,mass,roots,norm_mul,mul_pow,norm_prod,mirror_edge hr _ w hw']
    rw [←mul_assoc,translate_bell (z:=z) (w:=w) (t:=t) (by rw [hw',e]),mul_assoc]
    simp_rw [show ∀ b : ℂ, z - b + w = z + w - b by intro b; ring]
  have eq := circleAverage_congr_sphere (c:=0) (R:=r)
    (f₁:=fun w => bell z • ‖F w‖^2)
    (f₂:=fun w => exp t • mass (roots a) (z+w)) (fun w hw => he w hw)
  rw [circleAverage_fun_smul,circleAverage_fun_smul,smul_eq_mul,smul_eq_mul] at eq
  have h := mul_le_mul_of_nonneg_left (circle_square diff r) (bell_pos z).le
  rw [eq,hc,←mul_assoc] at h
  exact h

end Transposition
