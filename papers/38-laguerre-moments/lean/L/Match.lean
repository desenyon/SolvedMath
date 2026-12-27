module
public import L.Fan
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology MeasureTheory

theorem sqrt_unique {w z : ℂ} (h : z^2 = w) (hz : 0 < z.re) : w.sqrt = z := by
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ ((Cert.sqrt_square w).trans h.symm)).resolve_right
  intro he
  have hp : 0 ≤ w.sqrt.re := by rw [Cert.sqrt_re];positivity
  rw [he,neg_re] at hp
  linarith

def cosHalf (x : ℝ) := √2 * Real.cos (x/2)
def sinHalf (x : ℝ) := √2 * Real.sin (x/2)
def link (s : ℝ) (z : ℂ) (x : ℝ) := ((cosHalf x:ℂ) - origin s) / sinh z

theorem cosHalf_sq (x : ℝ) : cosHalf x ^ 2 = 1 + Real.cos x := by
  rw [cosHalf,mul_pow,Real.sq_sqrt (by norm_num),Real.cos_sq,show 2*(x/2)=x by ring]
  ring

theorem half_sq (x : ℝ) : sinHalf x ^ 2 + cosHalf x ^ 2 = 2 := by
  rw [cosHalf,sinHalf,mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,Real.sq_sqrt (by norm_num),mul_one]

theorem link_rate (s : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (link s z) (-(sinHalf x:ℂ)/2/sinh z) x := by
  have h : HasDerivAt cosHalf (-(sinHalf x)/2) x := by
    simpa only [cosHalf,sinHalf,one_div,←div_eq_mul_inv,mul_neg,mul_div_assoc,neg_div] using!
      (((Real.hasDerivAt_cos (x/2)).comp x ((hasDerivAt_id' x).div_const 2)).const_mul (√2))
  simpa only [ofReal_div,ofReal_ofNat,ofReal_neg] using!
    ((h.ofReal_comp.sub_const (origin s:ℂ)).div_const (sinh z))

variable {s p x : ℝ} {z : ℂ} (hs : s ∈ Ioo 0 4) (hz : z ∈ terrace)

include hs in
theorem link_start (z : ℂ) : link s z (startAngle s) = 0 := by
  have h : 0 ≤ cosHalf (startAngle s) := mul_nonneg (by positivity)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [show 0 ≤ startAngle s from Real.arccos_nonneg _,Real.pi_pos],
      by linarith [start_le s]⟩)
  have he : cosHalf (startAngle s) = origin s := by
    have e := cosHalf_sq (startAngle s)
    rw [startAngle,Real.cos_arccos (by linarith [hs.2]) (by linarith [hs.1])] at e
    unfold startAngle at *
    nlinarith [origin_sq hs,origin_pos hs]
  simp [link,he]

include hz in
theorem link_sinh (s x : ℝ) : link s z x * sinh z = (cosHalf x:ℂ) - origin s :=
  div_mul_cancel₀ _ (terrace_sub hz)

include hs hz
theorem coord_link (x : ℝ) : coord s z (link s z x) = level z x s := by
  have h₁ : sinh z ≠ 0 := terrace_sub hz
  have h₂ := hz.1
  have he := focus_eq s 0 hz.2
  rw [ofReal_zero,sub_zero,sliceD,ofReal_zero,zero_mul,sub_zero,kernelZ_eq h₂] at he
  have ho := congrArg ofReal (origin_sq hs)
  have hc := congrArg ofReal (cosHalf_sq x)
  push_cast at he ho hc
  rw [coord,link_sinh hz,link,level,ray,ofReal_cos]
  field_simp at he ⊢
  linear_combination he + 2*z*ho - 2*z*hc

theorem link_lim (hx : x ∈ Icc (startAngle s) Real.pi) :
    0 < sinHalf x ∧ (cover s z (link s z x)).sqrt = (sinHalf x:ℂ) ∧
    ∀ t ∈ Icc (0:ℝ) 1, cover s z (t*link s z x) ∈ slitPlane := by
  have h : 0 < sinHalf x := by
    have hp : 0 < startAngle s := Real.arccos_pos.mpr (by linarith [hs.1])
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
      (by linarith [hx.2,Real.pi_pos]))
  refine ⟨h,sqrt_unique ?_ h,?_⟩
  · rw [cover,rayPoint,link_sinh hz,add_sub_cancel,←ofReal_pow,←ofReal_pow]
    exact_mod_cast (show sinHalf x ^ 2 = 2 - cosHalf x ^ 2 by linarith [half_sq x])
  intro t ht
  rw [cover,rayPoint,mul_assoc,link_sinh hz]
  apply ray_slit hs _ ht
  rw [←ofReal_pow,ofReal_re]
  nlinarith [half_sq x]

theorem link_deriv (n : ℕ) (hx : x ∈ Icc (startAngle s) Real.pi) :
    HasDerivAt (fun y => correction n s (z,link s z y)) (-headTerm n s z x) x := by
  obtain ⟨hp,he,hc⟩ := link_lim hs hz hx
  have hd := (corr_v n hz.2 hc).scomp x (link_rate s z x)
  simp only [smul_eq_mul,ribbon,coord_link hs hz,he] at hd
  have hn := ofReal_ne_zero.mpr hp.ne'
  convert hd using 1 <;> try rfl
  unfold headTerm
  field_simp

theorem corr_head (n : ℕ) (hp : 1 + sliceD s p z = 0) :
    correction n s (z,shadow s p z) = -headInt n s z := by
  have he : link s z Real.pi = shadow s p z := by
    apply mul_right_cancel₀ (show sinh z ≠ 0 from terrace_sub hz)
    rw [link_sinh hz,shadow_mul hs p hz.2,light,hp]
    have h : (0:ℂ).sqrt=0 := by
      exact sq_eq_zero_iff.mp (Cert.sqrt_square _)
    simp [h,cosHalf]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y => correction n s (z,link s z y)) (f':=fun x => -headTerm n s z x)
    (fun _ h => link_deriv hs hz n (by rwa [uIcc_of_le (start_le s)] at h))
    ((head_ct n s z).neg.intervalIntegrable _ _)
  have hj : correction n s (z,0) = 0 := by simp [correction,tube,fan]
  rw [intervalIntegral.integral_neg,he,link_start hs,hj,sub_zero] at hi
  exact hi.symm
end Lag
