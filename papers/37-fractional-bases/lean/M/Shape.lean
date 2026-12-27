module
public import M.Functions

@[expose] public section
noncomputable section
namespace Modulus
open Real Set
variable {x y : ℝ}

theorem inc {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hp : ∀ t ∈ s, 0 ≤ f' t) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))

theorem valley {f f' : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hx : 0 < x) (hy : 0 < y) (left : ∀ t, 0 < t → t ≤ x → f' t ≤ 0)
    (right : ∀ t, x ≤ t → 0 ≤ f' t) : f x ≤ f y := by
  rcases le_total x y with h|h
  · have hh : MonotoneOn f (Ici x) := inc (convex_Ici x)
      (fun t ht => hd t (hx.trans_le ht)) (fun t ht => right t ht)
    exact hh (show x ∈ Ici x from le_rfl) h h
  have hh : MonotoneOn (fun t => -f t) (Icc y x) :=
    inc (convex_Icc _ _) (f':=fun t => -f' t)
      (fun t ht => (hd t (hy.trans_le ht.1)).neg)
      (fun t ht => neg_nonneg.mpr (left t (hy.trans_le ht.1) ht.2))
  exact neg_le_neg_iff.mp (hh ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h)

theorem tilt_mono : StrictMonoOn tilt (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun t ht => (tilt_deriv ht).continuousAt.continuousWithinAt)
  intro t ht
  have h : 0 < t := interior_subset ht
  rw [(tilt_deriv h).deriv]
  exact tiltD_pos h

theorem weight_mono : MonotoneOn weight (Ioi 0) := by
  apply inc (convex_Ioi _)
    (f':=fun x => 1-damp x*(1+x/(1+x)^3)) (fun _ hx => weight_deriv hx)
  intro t ht
  have h : 0 < t := ht
  have he : 1+t/(1+t)^3 ≤ exp (beta t) := by
    apply le_trans _ (add_one_le_exp _)
    unfold beta
    rw [add_comm]
    apply add_le_add_left
    field_simp
    linarith
  rw [sub_nonneg,damp,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact he

theorem per_unit_deriv (hx : 0 < x) :
    HasDerivAt (fun t => cost t/t) ((x*(x/(1+x))-cost x)/x^2) x := by
  convert (cost_deriv hx).div (hasDerivAt_id' x) hx.ne' using 1
  ring

theorem log_floor (hx : 0 < x) : x/(1+x) ≤ log (1+x) := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by positivity))
  rw [log_inv] at h
  have e : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  linarith

theorem per_unit_mono : MonotoneOn (fun t => cost t/t) (Ioi 0) := by
  apply inc (convex_Ioi _) (f':=fun t => (t*(t/(1+t))-cost t)/t^2)
    (fun _ hx => per_unit_deriv hx)
  intro t ht
  have h : 0 < t := ht
  apply div_nonneg _ (sq_nonneg _)
  have he : t*(t/(1+t)) = t-t/(1+t) := by field_simp; ring
  rw [he,cost]; linarith [log_floor h]

theorem slope_mono : MonotoneOn slope (Ioi 0) := by
  have e (t : ℝ) (ht : 0 < t) : slope t = 2*tilt t *weight t*(cost t/t) := by
    unfold slope weight; field_simp
  intro x hx y hy h
  rw [e x hx,e y hy]
  apply mul_le_mul _ (per_unit_mono hx hy h) (div_pos (cost_pos hx) hx).le
    (mul_nonneg (mul_nonneg (by norm_num) (tilt_pos hy).le) (weight_pos hy).le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tilt_mono.monotoneOn hx hy h) (by norm_num))
    (weight_mono hx hy h) (weight_pos hx).le (mul_nonneg (by norm_num) (tilt_pos hy).le)

end Modulus
