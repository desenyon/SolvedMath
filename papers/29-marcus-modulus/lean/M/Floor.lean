module
public import M.Spectral
public import M.Tilted
public import M.TraceCost
public import M.Induction

@[expose] public section
noncomputable section
namespace Modulus
open Finset Real
open scoped ComplexConjugate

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

theorem unit_estimate {I D : Type} [Fintype I] [LinearOrder I] [Fintype D] [DecidableEq D]
    [Nonempty D] {V : I × Bool → D → ℂ} (h : frame V) : estimate V :=
  via_floor (gaussian_floor D) h

end Modulus
