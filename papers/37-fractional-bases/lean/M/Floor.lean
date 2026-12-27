module
public import M.Spectral
public import M.Tilted
public import M.TraceCost
public import M.Balance
public import M.Small

@[expose] public section
noncomputable section
namespace Modulus
open Finset Real
open scoped ComplexConjugate

def Balanced {K D : Type} [Fintype K] [Fintype D] (V : K → D → ℂ) (x : K → ℝ) :=
  ∀ i, ∑ j, ‖gram V i j‖^2 * weight (x j) = x i

def GaussianFloor (D : Type) [Fintype D] :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (W : K → D → ℂ) (x : K → ℝ),
    (∀ i, gram W i i = 1) → (∀ i, 0 < x i) → Balanced W x →
      0 < (gram W).permanent.re ∧ ∑ i, ordinate (x i) ≤ 2*log (gram W).permanent.re

theorem gaussian_floor (D : Type) [Fintype D] [DecidableEq D] : GaussianFloor D := by
  intro K _ _ V x hu hx hb
  obtain ⟨W,l,he,hc,ha⟩ := spectral_rows V (fun i => weight (x i))
  have hl (d : D) : 0 ≤ l d := by
    rw [←hc d]
    exact sum_nonneg fun i _ => mul_nonneg (weight_pos (hx i)).le (sq_nonneg _)
  have hv (i : K) : normalized (W i) := by
    change gram W i i = 1
    rw [he,hu]
  have hs (i : K) : ∑ d, ‖W i d‖^2 = 1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_one]
    simpa [mul_comm,normalized] using hv i
  have hm (i : K) : ∑ d, ‖W i d‖^2 * l d = x i := (ha i).trans (hb i)
  have hr (i : K) : ∑ d, ‖W i d‖^2 * (1+l d) = 1+x i := by
    simp only [mul_add,mul_one,sum_add_distrib,hs,hm]
  have ht := trace_cost hx hl (fun i d => ‖W i d‖^2) (fun i d => sq_nonneg _) hs hm hc
  rw [←he]
  obtain ⟨hp,hh⟩ := variation hx hl hv hr
  refine ⟨hp,?_⟩
  simp only [ordinate,←mul_sum,sum_sub_distrib]
  linarith

end Modulus
