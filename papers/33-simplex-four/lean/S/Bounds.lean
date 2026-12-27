module
public import S.Average
@[expose] public section
noncomputable section
namespace Four
open Real Set
open scoped ComplexConjugate

theorem high_mem (x : ℝ) : high x ∈ Icc (0:ℝ) 1 := by
  unfold high
  constructor <;> linarith [neg_one_le_cos x,cos_le_one x]

theorem low_mem (x : ℝ) : low x ∈ Icc (0:ℝ) 1 := by
  unfold low
  constructor <;> linarith [neg_one_le_cos x,cos_le_one x]

theorem lin_bound {r p : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    |lin r p| ≤ 1 := by
  have ha : 0 ≤ 1+2*r-3*r^2 := by nlinarith [hr.1, hr.2]
  unfold lin
  rw [abs_le]
  constructor <;> nlinarith [hr.1,hr.2,mul_nonneg ha hp.1,
    mul_le_of_le_one_right ha hp.2]

theorem ap_bound {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖ap z‖ ≤ 1 := by
  rw [ap,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (1:ℂ) z,norm_one (α:=ℂ)]

theorem am_bound {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖am z‖ ≤ 1 := by
  rw [am,norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le (1:ℂ) z,norm_one (α:=ℂ)]

theorem mix_bound {a b p r : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hp : ‖p‖ ≤ 1) (hr : ‖r‖ ≤ 1) (y : ℝ) : ‖mix a b p r y‖ ≤ 2 := by
  unfold mix
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_ang,mul_one]
  linarith [mul_le_of_le_one_right (norm_nonneg a) hp,
    mul_le_of_le_one_right (norm_nonneg b) hr]

theorem coeffs_bound (x y : ℝ) : ‖plus x y‖ ≤ 4 ∧ ‖minus x y‖ ≤ 4 := by
  have h : ‖circlePt x‖ ≤ 1 := ap_bound (by simp)
  have g : ‖conj (circlePt x)‖ ≤ 1 := by simpa using h
  have h1 : ‖aa (circlePt x) (conj (circlePt x)) y‖ ≤ 2 :=
    mix_bound (ap_bound h) (am_bound h) (ap_bound g) (am_bound g) _
  have h2 : ‖bb (circlePt x) (conj (circlePt x)) y‖ ≤ 2 :=
    mix_bound (ap_bound h) (am_bound h) (am_bound g) (ap_bound g) _
  have h3 : ‖cc (circlePt x) (conj (circlePt x)) y‖ ≤ 2 :=
    mix_bound (am_bound h) (ap_bound h) (ap_bound g) (am_bound g) _
  have h4 : ‖dd (circlePt x) (conj (circlePt x)) y‖ ≤ 2 :=
    mix_bound (am_bound h) (ap_bound h) (am_bound g) (ap_bound g) _
  simp only [plus,minus,leftC,rightC,norm_mul,Complex.norm_conj,norm_ang,mul_one]
  constructor
  · exact (mul_le_mul h2 h4 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · exact (mul_le_mul h1 h3 (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem core_bound (x y t : ℝ) : ‖core x y t‖ ≤ 9 := by
  unfold core
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,norm_ang,mul_one]
  linarith [(coeffs_bound x y).1,(coeffs_bound x y).2,lin_bound (high_mem x) (high_mem y)]

@[fun_prop] theorem core_ct : Continuous (fun t : (ℝ × ℝ) × ℝ => core t.1.1 t.1.2 t.2) := by
  unfold core plus minus leftC rightC aa bb cc dd mix ap am lin
  fun_prop

end Four
