module
public import L.Ellipse

@[expose] public section
noncomputable section
namespace Lag
open Complex Set

def foot (c σ u : ℝ) := σ * √(1 - reach c u ^2)
def path (c σ u : ℝ) := site (height c u) (reach c u) (foot c σ u)

theorem site_deriv {h s d : ℝ → ℝ} {u a b : ℝ} (hn : d u ≠ 0)
    (hh : HasDerivAt h a u) (hs : HasDerivAt s b u)
    (hd : HasDerivAt d (-(s u * b)/d u) u) :
    HasDerivAt (fun z => site (h z) (s z) (d z))
      (direction (h u) (s u) (d u) * (↑(a/√(1+h u^2)) + ↑(b/d u)*I)) u := by
  have hl : 0 < 1+h u^2 := by positivity
  have hv := (((((hh.pow 2).const_add 1).sqrt hl.ne').mul hd).sub_const 1).ofReal_comp
  have hz := ((hh.mul hs).ofReal_comp.mul_const I)
  convert (hv.add hz).div_const (2:ℂ) using 1 <;> try rfl
  unfold direction
  apply Complex.ext <;> simp [-ofReal_mul,-ofReal_div,-ofReal_add,-ofReal_sub] <;> have := Real.sqrt_pos.mpr hl <;> field_simp <;> ring

namespace Turn
variable {c a u : ℝ} (t : Turn c a)
include t
theorem foot_eq (σ : ℝ) (hσ : σ^2=1) (hu : u ∈ Icc 0 a) :
    foot c σ u ^ 2 + reach c u ^ 2 = 1 := by
  have e : 0 ≤ 1 - reach c u ^ 2 := by
    rcases hu.1.eq_or_lt with h|h
    · simp [←h,reach]
    rcases hu.2.eq_or_lt with h'|h'
    · simp [h',t.reach_end]
    have g := t.reach_mem ⟨h,h'⟩
    nlinarith [g.1,g.2]
  rw [foot,mul_pow,hσ,one_mul,Real.sq_sqrt e]
  ring

theorem path_ct (σ : ℝ) : ContinuousOn (path c σ) (Icc 0 a) := by
  have h := t.height_ct
  have e := t.reach_ct
  unfold path site foot
  fun_prop

theorem path_upper (σ : ℝ) (hσ : σ^2=1) (hu : u ∈ Icc 0 a) : Upper (path c σ u) :=
  ellipse_upper (t.height_pos hu) (Real.sqrt_nonneg _) (t.foot_eq σ hσ hu)

theorem path_deriv (σ : ℝ) (hσ : σ^2=1) (hu : u ∈ Ioo 0 a) :
    ∃ A B : ℝ, 0 < σ*B ∧ HasDerivAt (path c σ)
      (direction (height c u) (reach c u) (foot c σ u)*(↑A+↑B*I)) u := by
  obtain ⟨v,hv,hg⟩ := t.reach_deriv hu
  obtain ⟨w,he⟩ := t.height_deriv hu
  have hr := t.reach_mem hu
  have hs : 0 < 1-reach c u^2 := by nlinarith [hr.1,hr.2]
  have hn : 0 < σ*foot c σ u := by
    rw [foot,←mul_assoc,←sq,hσ,one_mul]
    exact Real.sqrt_pos.mpr hs
  have hd : foot c σ u ≠ 0 := right_ne_zero_of_mul hn.ne'
  have hf : HasDerivAt (foot c σ) (-(reach c u*v)/foot c σ u) u := by
    convert (((hg.pow 2).const_sub 1).sqrt hs.ne').const_mul σ using 1 <;> try rfl
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    rw [eq_comm,eq_div_iff hd,foot]
    have := Real.sqrt_pos.mpr hs
    field_simp
    linear_combination - reach c u * hσ
  refine ⟨_,_,?_,site_deriv hd he hg hf⟩
  rw [←mul_div_assoc]
  rw [← mul_div_mul_right _ _ (show σ ≠ 0 from left_ne_zero_of_mul hn.ne')]
  apply div_pos
  · rw [mul_right_comm,←sq,hσ,one_mul];exact hv
  · rwa [mul_comm]
end Turn
end Lag
