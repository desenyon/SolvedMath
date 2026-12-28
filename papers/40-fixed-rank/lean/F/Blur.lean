module
public import F.Shift

@[expose] public section
noncomputable section
namespace Fixed
open Real MeasureTheory Set

def normal (y : ℝ) := exp (-1*y^2) / √π

theorem normal_int : Integrable normal :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).div_const _

theorem normal_total : ∫ y, normal y = 1 := by
  unfold normal
  rw [integral_div,integral_gaussian,div_one,div_self (by positivity)]

theorem normal_pos (y : ℝ) : 0 < normal y := by unfold normal; positivity

def J (w b x : ℝ) := (√w / √(w+b)) * exp (-(x^2/(w+b)))

theorem J_range {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) (x : ℝ) :
    J w b x ∈ Icc (0:ℝ) 1 := by
  apply icc_mul _ (e_range (by positivity))
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (sqrt_le_sqrt (by linarith))⟩

theorem gaussian_shift {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ y : ℝ, normal y * exp (-((b+y)^2/a))) =
      (√a/√(a+1)) * exp (-(b^2/(a+1))) := by
  have e (y : ℝ) : normal y * exp (-((b+y)^2/a)) =
      exp (-((a+1)/a) * (b/(a+1)+y)^2) * (exp (-(b^2/(a+1))) / √π) := by
    rw [normal,div_mul_eq_mul_div,← mul_div_assoc,← exp_add,← exp_add]
    congr 2
    field_simp; ring
  simp_rw [e]
  rw [integral_mul_const,integral_add_left_eq_self (fun z => exp (-((a+1)/a)*z^2)),
    integral_gaussian,div_div_eq_mul_div,sqrt_div (by positivity),sqrt_mul pi_pos.le]
  field_simp

theorem J_blur {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) (x c : ℝ) :
    (∫ y : ℝ, normal y * J w b (x+c*y)) = J w (b+c^2) x := by
  by_cases hc : c = 0
  · simp [hc,integral_mul_const,normal_total]
  let A := (w+b)/c^2
  have ha : 0 < A := by unfold A; positivity
  have e (y : ℝ) : normal y * J w b (x+c*y) =
      √w / √(w+b) * (normal y * exp (-((x/c+y)^2/A))) := by
    have he : (x+c*y)^2/(w+b) = (x/c+y)^2/A := by unfold A; field_simp
    rw [J,he,mul_left_comm]
  simp_rw [e]
  have ht : A+1 = (w+(b+c^2))/c^2 := by unfold A; field_simp; ring
  rw [integral_const_mul,gaussian_shift ha,ht,J,div_pow,div_div_div_cancel_right₀ (by positivity : c^2 ≠ 0)]
  unfold A
  rw [sqrt_div (by positivity),sqrt_div (by positivity),div_div_div_cancel_right₀ (by positivity)]
  field_simp

variable {κ : Type} [Fintype κ]
def block (w : ℝ) (b x : κ → ℝ) := ∏ k, J w (b k) (x k)
def mix (b x : κ → ℝ) := ∫ w in Ioi 0, g 0 w * block w b x

theorem block_range {w : ℝ} (hw : 0 < w) {b : κ → ℝ} (hb : ∀ l, 0 ≤ b l) (x : κ → ℝ) :
    block w b x ∈ Icc (0:ℝ) 1 := by
  exact ⟨Finset.prod_nonneg fun k _ => (J_range hw (hb k) _).1,
    Finset.prod_le_one₀ (fun k _ => (J_range hw (hb k) _).1)
      fun k _ => (J_range hw (hb k) _).2⟩

theorem block_blur [DecidableEq κ] {w : ℝ} (hw : 0 < w) {b : κ → ℝ} (hb : ∀ l, 0 ≤ b l)
    (x : κ → ℝ) (k : κ) (c : ℝ) :
    (∫ y, normal y * block w b (fun l => x l + if l = k then c*y else 0)) =
      block w (fun l => b l + if l=k then c^2 else 0) x := by
  let C := ∏ l ∈ Finset.univ.erase k, J w (b l) (x l)
  have he (z : ℝ) : block w b (fun l => x l + if l=k then c*z else 0) =
      J w (b k) (x k+c*z) * C := by
    unfold block
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k) ]
    simp only [ite_true]
    exact congrArg _ (Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1])
  simp_rw [he,← mul_assoc]
  rw [integral_mul_const,J_blur hw (hb _),block,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]

theorem mix_blur [DecidableEq κ] {b : κ → ℝ} (hb : ∀ l, 0 ≤ b l)
    (x : κ → ℝ) (k : κ) (c : ℝ) :
    (∫ y, normal y * mix b (fun l => x l + if l = k then c*y else 0)) =
      mix (fun l => b l + if l=k then c^2 else 0) x := by
  let f := fun (y w : ℝ) => normal y * (g 0 w *
    block w b (fun l => x l + if l = k then c*y else 0))
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (normal_int.mul_prod (g_int 0)).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry f block normal J
      simp_rw [show ∀ (l : κ) (z : ℝ), (if l=k then c*z else 0) = (if l=k then c else 0)*z by intros; split <;> simp]
      fun_prop
    have he : volume.prod (volume.restrict (Ioi (0:ℝ))) = ((volume : Measure ℝ).prod volume).restrict ((univ : Set ℝ) ×ˢ Ioi 0) := by rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [he]
    filter_upwards [ae_restrict_mem (MeasurableSet.prod .univ measurableSet_Ioi)] with z hz
    have hx := block_range (show 0 < z.2 from hz.2) hb
      (fun l => x l + if l=k then c*z.1 else 0)
    have ha := (normal_pos z.1).le
    have hg := g_nonneg 0 z.2
    rw [Real.norm_eq_abs, Function.uncurry]
    unfold f
    rw [abs_of_nonneg (mul_nonneg ha (mul_nonneg hg hx.1))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hx.2) ha
  unfold mix
  simp_rw [← integral_const_mul (normal _)]
  rw [integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  unfold f
  simp_rw [mul_left_comm (normal _) (g 0 w)]
  rw [integral_const_mul,block_blur hw hb]
