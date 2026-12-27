module
public import M.Tangent

@[expose] public section
noncomputable section
namespace Modulus
open Real Set
variable {x r : ℝ}

theorem cost_floor (hx : 0 < x) : x^2/(2*(1+x)) ≤ cost x := by
  let f := fun t => cost t - t^2/(2*(1+t))
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^2/(2*(1+t)^2)) t := by
    have a := hasDerivAt_id' t
    have h : HasDerivAt cost (t/(1+t)) t := by
      unfold cost
      convert a.sub ((a.const_add 1).log (by change 1+t ≠ 0; positivity)) using 1
      field_simp; ring
    unfold f
    convert h.sub ((a.pow 2).div ((a.const_add 1).const_mul 2) (by change 2*(1+t) ≠ 0; positivity)) using 1
    simp only [Pi.pow_apply]
    field_simp; ring
  have hm : MonotoneOn f (Ici 0) := inc (convex_Ici _) hd
    (fun t ht => by have h : 0 ≤ t := ht; positivity)
  have h := hm (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx.le hx.le
  simpa [f,show cost 0=0 by simp [cost]] using h

theorem loss_bound (hx : 0 < x) : x/(1+x)*tilt x ≤ 3/8*x^3 := by
  have he : beta x ≤ 3/8*exp (beta x) := by
    have h := add_one_le_exp (beta x-1)
    rw [exp_sub,sub_add_cancel,le_div_iff₀ (exp_pos _)] at h
    nlinarith [beta_pos hx,mul_le_mul_of_nonneg_left exp_one_gt_d9.le (beta_pos hx).le]
  have hb : damp x ≤ 3/8*(x*(1+x)) := by
    have h := (div_le_iff₀ (exp_pos (beta x))).mpr he
    rw [damp,exp_neg]
    rw [div_eq_mul_inv,show beta x = 1/(x*(1+x)) from rfl] at h
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at h
    exact h
  unfold tilt
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ x/(1+x) by positivity)) (show 0 ≤ x/(1+x) by positivity))
  field_simp
  nlinarith [show 0 ≤ x by positivity]

theorem phi_floor (hx : 0 < x) : cost x - 3/32*x^4 ≤ phi x := by
  let f := fun t => phi t - cost t + 3/32*t^4
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (3/8*t^3-t/(1+t)*tilt t) t := by
    unfold f
    convert ((phi_deriv ht).sub (cost_deriv ht)).add (((hasDerivAt_id' t).pow 4).const_mul
      (3/32:ℝ)) using 1
    norm_num; ring
  have hm : MonotoneOn f (Ioi 0) := inc (convex_Ioi _) hd
    (fun _ ht => sub_nonneg.mpr (loss_bound ht))
  suffices 0 ≤ f x by unfold f at this; linarith
  by_contra! h
  let t := min x (-f x / 2)
  have ht : 0 < t := lt_min hx (by linarith)
  have he := hm ht hx (min_le_left _ _)
  have hl : -t ≤ f t := by
    unfold f phi cost
    nlinarith [tail_nonneg (beta_pos ht),damp_lt ht,sq_nonneg (t^2)]
  linarith [show t ≤ -f x/2 from min_le_right _ _]

theorem small_lower (hr : 0 < r) (h : r ≤ 1/10) :
    r^2/2 < lower r := by
  let y := sqrt r
  have hy : 0 < y := sqrt_pos.mpr hr
  have he : y^2 = r := sq_sqrt hr.le
  have hb : y ≤ 317/1000 := by nlinarith
  have hf : (1+y)*(1+r) < 16/11 := by
    nlinarith [mul_le_mul (show 1+y ≤ 1+317/1000 by linarith)
      (show 1+r ≤ 1+1/10 by linarith) (by linarith) (by norm_num)]
  have hk : 11/32*r^2 < r/(1+r)*cost y := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (cost_floor hy) (by positivity))
    rw [he]
    field_simp
    linarith
  have ht := phi_floor hy
  rw [show y^4=r^2 by rw [←he]; ring] at ht
  have ha : r/(1+r)*cost y = cost y - cost y/(1+r) := by field_simp;ring
  apply lt_of_lt_of_le _ (optimum hy hr)
  linarith

end Modulus
