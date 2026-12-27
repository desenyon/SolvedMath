module
public import R.Scale
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
@[expose] public section
noncomputable section
namespace Plane
open Finset Real MeasureTheory

def radial (k : ℕ) (c t : ℝ) := exp (-t)*t^k*c
def domain := Set.Ioi (0:ℝ)

theorem radial_int (k : ℕ) (c : ℝ) :
    IntegrableOn (radial k c) domain ∧ (∫ t in domain, radial k c t) = fac k * c := by
  have p : 0 < (k:ℝ)+1 := by positivity
  have a := Real.GammaIntegral_convergent p
  have b := Real.Gamma_eq_integral p
  rw [Real.Gamma_nat_eq_factorial] at b
  simp only [add_sub_cancel_right,Real.rpow_natCast] at a b
  unfold radial domain
  rw [integral_mul_const,←b]
  exact ⟨a.mul_const _,rfl⟩

def mixSum (l m : ℕ) (c : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range l, radial (m-k) (c k) t

theorem mix_int (l m : ℕ) (c : ℕ → ℝ) :
    IntegrableOn (mixSum l m c) domain ∧
    (∫ t in domain, mixSum l m c t) = ∑ k ∈ range l, fac (m-k)*c k := by
  unfold mixSum
  constructor
  · exact integrable_finsetSum _ (fun k _ => (radial_int (m-k) (c k)).1)
  · rw [integral_finsetSum _ (fun k _ => (radial_int (m-k) (c k)).1)]
    exact sum_congr rfl fun k _ => (radial_int (m-k) (c k)).2

variable {I : Type} [DecidableEq I] (a b : I → ℝ) (s : Finset I)

theorem two_var {n : ℕ} (hn : 40 ≤ n) (hs : s.card < 2*n) :
    (∑ k ∈ range (2*n), fac (s.card-k)*numLine a b s k) ≤
    sharp * ∑ k ∈ range (2*n), fac (s.card-k)*denLine a b s k := by
  rw [←(mix_int _ _ _).2,←(mix_int _ _ _).2,←integral_const_mul]
  apply setIntegral_mono_on (mix_int _ _ _).1 ((mix_int _ _ _).1.const_mul sharp)
    measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have h := mul_le_mul_of_nonneg_left (scaled a b s hn hs (le_of_lt ht)) (exp_pos (-t)).le
  unfold mixSum radial
  rw [mul_left_comm (exp (-t)) sharp] at h
  simpa only [mul_sum,mul_assoc] using h
end Plane
