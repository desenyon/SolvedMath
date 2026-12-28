module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
namespace Dyadic
open Finset Real
open scoped ComplexConjugate
variable {q t b : ℕ}

def χ (q : ℕ) (z : ℤ) : ℂ :=
  Complex.exp ((z:ℂ) / q * (2 * π * Complex.I))

theorem χ_add (q : ℕ) (x y : ℤ) : χ q (x+y) = χ q x * χ q y := by
  simp [χ,add_div, _root_.add_mul,Complex.exp_add]

theorem χ_one (hq : 0 < q) (z : ℤ) : χ q z = 1 ↔ (q:ℤ) ∣ z := by
  have hu : (2 * (π:ℂ) * Complex.I) ≠ 0 := by
    have : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold χ
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,e⟩
    refine ⟨k,?_⟩
    have eq := (div_eq_iff hq').mp (mul_right_cancel₀ hu e)
    rw [_root_.mul_comm] at eq
    exact_mod_cast eq
  · rintro ⟨k,rfl⟩
    exact ⟨k,by push_cast; field_simp⟩

theorem χ_mod (hq : 0 < q) {a c : ℤ} (he : (q:ℤ) ∣ a-c) : χ q a = χ q c := by
  have e := χ_add q (a-c) c
  rw [(χ_one hq _).mpr he,sub_add_cancel,_root_.one_mul] at e
  exact e

theorem χ_norm (q : ℕ) (z : ℤ) : ‖χ q z‖ = 1 := by
  rw [χ,← _root_.mul_assoc]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I (z / (q:ℝ) * (2 * π))

theorem orthogonality (hq : 0 < q) (z : ℤ) :
    ∑ t ∈ range q, χ q (t*z) = if (q:ℤ) ∣ z then (q:ℂ) else 0 := by
  have eq (t : ℕ) : χ q (t*z) = χ q z ^ t := by
    unfold χ
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [eq]
  split
  next e => simp [(χ_one hq z).mpr e]
  next e =>
    rw [geom_sum_eq (mt (χ_one hq z).mp e),← eq,
      (χ_one hq _).mpr (dvd_mul_right _ _),sub_self,zero_div]

def mass (q : ℕ) (z : ℤ) : ℝ := ‖(1+χ q z) / 2‖

theorem mass_nonneg (q : ℕ) (z : ℤ) : 0 ≤ mass q z := norm_nonneg _

theorem mass_cos (q : ℕ) (z : ℤ) : mass q z = |cos (π * z / q)| := by
  let x := π * z / q
  have e : (1+χ q z)/2 =
      Complex.exp ((x:ℂ)*Complex.I) * (cos x : ℂ) := by
    rw [Complex.ofReal_cos,Complex.cos,mul_div_assoc',_root_.mul_add,
      ← Complex.exp_add,← Complex.exp_add]
    have a : (x:ℂ)*Complex.I + - (x:ℂ)*Complex.I = 0 := by ring
    rw [a,Complex.exp_zero,_root_.add_comm]
    unfold χ x
    push_cast
    ring_nf
  rw [mass,e,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    _root_.one_mul]

theorem mass_le (q : ℕ) (z : ℤ) : mass q z ≤ 1 := (mass_cos q z).trans_le (abs_cos_le_one _)

def rate (q b : ℕ) : ℝ := 2*b / (q:ℝ)^2

theorem cosine_bound (hq : 0 < q) (ht : 2*t ≤ q) (b : ℕ) :
    |cos (π * t / q)|^b ≤ (exp (-(rate q b)))^t := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  have u : 2*(t:ℝ) ≤ q := by exact_mod_cast ht
  have p := pi_pos
  let y := π * t / q
  have a : 0 ≤ y := by unfold y; positivity
  have g : y ≤ π/2 := by
    apply (div_le_iff₀ h).mpr
    nlinarith
  have c := cos_nonneg_of_mem_Icc (show y ∈ Set.Icc _ _ from ⟨by linarith,g⟩)
  have m := cos_le_one_sub_mul_cos_sq (show |y| ≤ π by rw [abs_of_nonneg a];linarith)
  have e : 2 / π ^ 2 * y^2 = 2*(t:ℝ)^2 / (q:ℝ)^2 := by unfold y; field_simp
  have j : (t:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) t
  have r : |cos y| ≤ exp (-(2*(t:ℝ) / (q:ℝ)^2)) := by
    rw [abs_of_nonneg c]
    apply m.trans
    rw [e]
    apply le_trans _ (add_one_le_exp _)
    have x := div_le_div_of_nonneg_right (show 2*(t:ℝ) ≤ 2*(t:ℝ)^2 by linarith)
      (sq_nonneg (q:ℝ))
    linarith
  apply (pow_le_pow_left₀ (abs_nonneg _) r b).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,rate]
  exact le_of_eq (congrArg exp (by ring))
