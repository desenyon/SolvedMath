module
public import L.Basic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section
namespace Lag
open Complex Finset

def Upper (z : ℂ) := 0 < z.im ∨ (z.im = 0 ∧ z.re ≠ 0)
theorem Upper.ne {z : ℂ} (h : Upper z) : z ≠ 0 := by
  rintro rfl
  simp [Upper] at h

def Jump (f : ℂ → ℂ) (c : ℝ) :=
  ∃ G : ℂ → ℂ, (∀ z, Upper z → HasDerivAt G (f z / z) z) ∧
    ∀ x y : ℝ, 0 < x → y < 0 → (G y).im - (G x).im = Real.pi*c

theorem pull_im {G : ℂ → ℂ} {x : ℝ} {v : ℂ} (h : HasDerivAt G v (x:ℂ)) :
    HasDerivAt (fun t : ℝ => (G t).im) v.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal

def slopeExp (c : ℝ) := dslope (fun z : ℂ => exp (c*z)) 0

theorem slopeExp_eq (c : ℝ) {z : ℂ} (h : z ≠ 0) :
    slopeExp c z = (exp (c*z)-1)/z := by
  rw [slopeExp,dslope_of_ne _ h,slope_def_field,mul_zero,exp_zero,sub_zero]

theorem slopeExp_real (c x : ℝ) : (slopeExp c x).im = 0 := by
  by_cases h : x = 0
  · rw [h,ofReal_zero,slopeExp,dslope_same,
      (((hasDerivAt_id' (0:ℂ)).const_mul (c:ℂ)).cexp).deriv]
    simp
  · rw [slopeExp_eq c (ofReal_ne_zero.mpr h),←ofReal_mul,←ofReal_exp,
      ←ofReal_one,←ofReal_sub,←ofReal_div,ofReal_im]

theorem jump_exp (c : ℝ) : Jump (fun z => exp (c*z)) 1 := by
  have hd : Differentiable ℂ (slopeExp c) := by
    rw [slopeExp,←differentiableOn_univ,differentiableOn_dslope (by simp)]
    exact (show Differentiable ℂ (fun z : ℂ => exp (c*z)) by fun_prop).differentiableOn
  obtain ⟨F,hF⟩ := hd.isExactOn_univ
  have hc (x y : ℝ) : (F y).im = (F x).im := by
    have hh (t : ℝ) : HasDerivAt (fun u : ℝ => (F u).im) 0 t :=
      (slopeExp_real c t) ▸ pull_im (x:=t) (hF t (Set.mem_univ _))
    exact is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
      (fun t => (hh t).deriv) y x
  refine ⟨fun z => F z + log (-I*z),?_,?_⟩
  · intro z h
    have hl : -I*z ∈ slitPlane := by
      simp [mem_slitPlane_iff]
      exact h.imp_right And.right
    have e := (Complex.hasDerivAt_log hl).comp z ((hasDerivAt_id' z).const_mul (-I))
    convert (hF z (Set.mem_univ _)).add e using 1 <;> try rfl
    rw [slopeExp_eq c h.ne]
    have := h.ne
    field_simp
    ring
  · intro x y hx hy
    have h₁ : (-I*(y:ℂ)).arg = Real.pi/2 := by simp [arg_eq_pi_div_two_iff,hy]
    have h₂ : (-I*(x:ℂ)).arg = -(Real.pi/2) := by simp [arg_eq_neg_pi_div_two_iff,hx]
    simp only [add_im,log_im,h₁,h₂,hc x y]
    ring

end Lag
