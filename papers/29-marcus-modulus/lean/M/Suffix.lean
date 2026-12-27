module
public import M.Mean
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

def mass (y : I → ℝ) (τ : Perm I) (k : I) : ℝ :=
  ∑ l, if k ≤ l then y (τ l) else 0

def tailSize (k : I) : ℝ := ∑ l : I, if k ≤ l then (1 : ℝ) else 0

theorem tailSize_pos (k : I) : 0 < tailSize k := by
  apply sum_pos'
  · intro l _; split <;> norm_num
  · exact ⟨k,mem_univ _,by simp⟩

def exposure (y : I → ℝ) :=
  mean fun τ : Perm I => ∑ k, y (τ k) * log (mass y τ k)

theorem mass_swap (y : I → ℝ) (τ : Perm I) {k l : I} (h : k ≤ l) :
    mass y (τ * swap k l) k = mass y τ k := by
  apply Fintype.sum_equiv (swap k l)
  intro a
  have hh : k ≤ swap k l a ↔ k ≤ a := by
    rw [swap_apply_def]
    split
    · subst a; simp [h]
    · split
      · subst a; simp [h]
      · rfl
  simp only [Perm.mul_apply,hh]

def xl (x : ℝ) := x * log x

theorem exposure_term (y : I → ℝ) (k : I) :
    mean (fun τ : Perm I => y (τ k) * log (mass y τ k)) =
    mean (fun τ : Perm I => (tailSize k)⁻¹ * xl (mass y τ k)) := by
  have step (l : I) (h : k ≤ l) :
      mean (fun τ : Perm I => y (τ k) * log (mass y τ k)) =
      mean (fun τ : Perm I => y (τ l) * log (mass y τ k)) := by
    rw [←mean_order (swap k l) (fun τ => y (τ k) * log (mass y τ k))]
    apply mean_congr
    intro τ
    rw [mass_swap y τ h, Perm.mul_apply,swap_apply_left]
  rw [mean_mul,←div_eq_inv_mul,eq_div_iff (tailSize_pos k).ne',tailSize,mul_sum]
  simp only [xl,mass,sum_mul,mean_sum]
  apply sum_congr rfl
  intro l _
  by_cases h : k ≤ l
  · simp only [ite_eq_left h,mul_one]
    exact step l h
  · simp only [ite_eq_right h,mul_zero,zero_mul,mean_const]

theorem exposure_eq (y : I → ℝ) :
    exposure y = mean fun τ : Perm I => ∑ k, (tailSize k)⁻¹ * xl (mass y τ k) := by
  rw [exposure,mean_sum,mean_sum]
  exact sum_congr rfl fun k _ => exposure_term y k

theorem mass_pos {x : I → ℝ} (h : ∀ i, 0 ≤ x i) (τ : Perm I) (k : I) :
    0 ≤ mass x τ k := by
  apply sum_nonneg
  intro l _
  split
  · apply h
  · exact le_rfl

theorem exposure_convex {x y z : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (e : ∀ i, z i = a*x i + b*y i) :
    exposure z ≤ a*exposure x + b*exposure y := by
  rw [exposure_eq,exposure_eq,exposure_eq,←mean_mul,←mean_mul b,←mean_add]
  apply mean_mono
  intro τ
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  have h : mass z τ k = a * mass x τ k + b * mass y τ k := by
    simp only [mass,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro l _
    split
    · apply e
    · simp
  rw [h]
  have w : xl (a * mass x τ k + b * mass y τ k) ≤
      a * xl (mass x τ k) + b * xl (mass y τ k) :=
    convexOn_mul_log.2 (mass_pos hx τ k) (mass_pos hy τ k) ha hb hab
  apply le_trans (mul_le_mul_of_nonneg_left w (inv_nonneg.mpr (tailSize_pos k).le))
  exact le_of_eq (by ring)

end Modulus
