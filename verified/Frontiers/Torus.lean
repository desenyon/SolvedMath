import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Frontiers.Orientation
import Frontiers.Extremum
/-! Exact coefficient extraction on a product of normalized circles.
Angles are in turns. A full turn is one unit. -/
noncomputable section
namespace Torus
open MeasureTheory AddCircle Finset
abbrev T := AddCircle (1:ℝ)
variable {I C E : Type} [Fintype I] [Fintype C] [Fintype E] [DecidableEq E]

lemma orth (m n : ℕ) :
    (∫ x : T, fourier ((m:ℤ) + -(n:ℤ)) x) = if m=n then 1 else 0 := by
  rw [volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
  by_cases h : m=n
  · rw [if_pos h,h,add_neg_cancel]
    simp_rw [fourier_zero,integral_const,measureReal_univ_eq_one,one_smul]
  rw [if_neg h]
  have z : (m:ℤ) + -(n:ℤ) ≠ 0 := by omega
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index z zero_lt_one)

omit [Fintype E] in
lemma fourier_sum (e : Finset E) (a : E → ℕ) (z : T) :
    fourier (↑(∑ j ∈ e, a j) : ℤ) z = ∏ j ∈ e, fourier (a j : ℤ) z := by
  induction e using Finset.induction_on with
  | empty => rw [sum_empty,Nat.cast_zero,fourier_zero,prod_empty]
  | @insert j e hj ih => rw [sum_insert hj,Nat.cast_add,fourier_add,ih,prod_insert hj]

def mono (t : I → ℕ) (x : I → T) := ∏ i, fourier (↑(t i) : ℤ) (x i)
def phase (t : I → ℕ) (x : I → T) := ∏ i, fourier (-(t i : ℤ)) (x i)
def factor (P : E → C → I → ℕ) (x : I → T) (j : E) :=
  (∑ c, mono (P j c) x) / Fintype.card C
def integrand (P : E → C → I → ℕ) (t : I → ℕ) (x : I → T) :=
  phase t x * ∏ e, factor P x e

lemma mono_int (s t : I → ℕ) :
    (∫ x : I → T, phase t x * mono s x) = if ∀ i ∈ (univ : Finset I), s i = t i then 1 else 0 := by
  simp only [phase,mono,←prod_mul_distrib,←fourier_add]
  simp_rw [add_comm (-(↑(t _) : ℤ))]
  rw [integral_fintype_prod_eq_prod I (fun i x => fourier ((s i:ℤ) + -(t i:ℤ)) (x : T))]
  simp_rw [orth,prod_boole]

lemma mono_cont (s t : I → ℕ) : Continuous (fun x : I → T => phase t x * mono s x) := by
  unfold phase mono
  exact (continuous_finset_prod _ fun i _ => (fourier _).continuous.comp (continuous_apply i)).mul
    (continuous_finset_prod _ fun i _ => (fourier _).continuous.comp (continuous_apply i))

def total (P : E → C → I → ℕ) (a : E → C) (i : I) := ∑ j, P j (a j) i

theorem expand (P : E → C → I → ℕ) (t : I → ℕ) (x : I → T) :
    integrand P t x =
      (∑ a : E → C, phase t x * mono (total P a) x) / (Fintype.card C : ℂ)^Fintype.card E := by
  have e (a : E → C) : mono (total P a) x = ∏ j, mono (P j (a j)) x := by
    unfold mono total
    simp_rw [fourier_sum];rw [prod_comm]
  unfold integrand factor
  simp_rw [e,prod_div_distrib,prod_const,card_univ,← mul_sum,
    Fintype.prod_sum (κ:=fun _ : E => C) (fun i c => mono (P i c) x)]
  rw [mul_div_assoc]

theorem extraction (P : E → C → I → ℕ) (t : I → ℕ) (W : Finset (E → C))
    (ok : ∀ a, a ∈ W ↔ ∀ i, total P a i = t i) :
    (∫ x, integrand P t x) = W.card / (Fintype.card C : ℂ)^Fintype.card E := by
  classical
  simp_rw [expand]
  rw [integral_div,integral_finset_sum _ (fun a _ =>
    (mono_cont (total P a) t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1
  have b (a : E → C) : (∫ x : I → T, phase t x * mono (total P a) x) =
      if a ∈ W then 1 else 0 := by
    rw [mono_int]
    simp [ok]
  simp_rw [b]
  simp

theorem coefficient_bound (P : E → C → I → ℕ) (t : I → ℕ) (W : Finset (E → C))
    (ok : ∀ a, a ∈ W ↔ ∀ i, total P a i = t i) :
    (W.card : ℝ) / (Fintype.card C : ℝ)^Fintype.card E ≤
    ∫ x : I → T, ∏ j, ‖factor P x j‖ := by
  have h := norm_integral_le_integral_norm (μ:=volume) (integrand P t)
  rw [extraction P t W ok] at h
  have a (x : I → T) : ‖integrand P t x‖ = ∏ j, ‖factor P x j‖ := by
    simp [integrand,phase,norm_mul,norm_prod,Circle.norm_coe]
  simpa only [norm_div,norm_pow,Complex.norm_natCast,a] using h
end Torus
