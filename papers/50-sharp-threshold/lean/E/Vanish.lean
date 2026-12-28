module
public import E.Parameters

@[expose] public section
noncomputable section
namespace Expo.Data
open Filter Real
open scoped Classical Topology
variable {e c : ℝ}

theorem v_limit (p : 0 < e) (c : ℝ) :
    Tendsto (fun x => (model e c x).V 0 / log x) atTop (𝓝 0) := by
  have h := (tendsto_log_atTop.const_div_atTop (log (16/e^2+1))).add
    ((logpow 1).comp tendsto_log_atTop)
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_nonneg (V_nn _ _) (log_pos hx).le
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx
  have a : 0 < log x := by linarith
  simp only [Function.comp_apply,pow_one,V,model,Nat.cast_zero,zero_add,log_one,sub_zero]
  rw [← add_div,← log_mul (by positivity) a.ne']
  apply div_le_div_of_nonneg_right _ a.le
  apply max_le
  · exact log_nonneg (by nlinarith [show 0 ≤ 16/e^2 by positivity])
  exact log_le_log (by positivity) (by linarith)

theorem margin_limit (p : 0 < e) (q : 0 < c) :
    Tendsto (fun x => (model e c x).margin) atTop (𝓝 0) := by
  have a := tendsto_log_atTop.const_div_atTop (1/e^3)
  have b := (product_limit (e^2/2) (by positivity)).const_mul (1/e+2)
  have d := scale_limit e p
  have z := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (48/e^2+1)
  have j := (logpow 1).const_mul (3/e)
  have k := tendsto_log_atTop.const_div_atTop (2*(100/c)/(e*(1+100*e)))
  have t := ((((a.add b).add d).add z).add j).add k
  simp only [_root_.add_zero,mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have X : 0 < x := by linarith
  simp only [margin,base,tax,model,id_eq,pow_one]
  rw [show e*x*((1+100*e)*log x/x)=e*(1+100*e)*log x by field_simp]
  have j := log_pos hx
  field_simp
  ring

theorem toll_limit (p : 0 < e) (q : 0 < c) :
    Tendsto (fun x => (model e c x).toll 0) atTop (𝓝 0) := by
  have t := (v_limit p c).const_mul ((100/c)/(e*(1+100*e)))
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have X : 0 < x := by linarith
  change _ = (100/c)*(model e c x).V 0/(e*x*((1+100*e)*log x/x))
  rw [show e*x*((1+100*e)*log x/x)=e*(1+100*e)*log x by field_simp]
  have j := log_pos hx
  field_simp

theorem height_limit (p : 0 < e) (u : e ≤ 1/1000) (_q : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (model e c x).height x 0 ≤ -(e*log x) := by
  have d := (v_limit p c).const_mul (100/c)
  rw [mul_zero] at d
  filter_upwards [eventually_gt_atTop (1:ℝ), d.eventually_le_const p,
    (tendsto_log_atTop.const_mul_atTop p).eventually (eventually_ge_atTop 1)]
    with x hx a b
  have l := log_pos hx
  have t : 0 < x := by linarith
  have h : log (x+1) ≤ log x + 1 := by
    have v := log_le_sub_one_of_pos (div_pos (by linarith : 0 < x+1) t)
    rw [log_div (by linarith) t.ne'] at v
    linarith only [v,show (x+1)/x ≤ 2 by rw [div_le_iff₀ t];linarith]
  rw [← mul_div_assoc,div_le_iff₀ l] at a
  let k := (model e c x).V 0
  change (100/c)*k ≤ _ at a
  rw [height,Nat.cast_zero,sub_zero,zero_add,log_one,sub_zero]
  change e*((1+100*e)*log x/x)*x-(1+100*e)*log x/x*x +
    e*((1+100*e)*log x/x)*x+(1+20*e)*log (x+1)+100/c*k ≤ _
  rw [mul_assoc,div_mul_cancel₀ _ t.ne']
  linarith only [a,b,u,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+20*e by positivity),
    mul_le_mul_of_nonneg_right u (mul_pos p l).le]

theorem wall_limit (p : 0 < e) (u : e ≤ 1/1000) (q : 0 < c) :
    Tendsto (fun x => (model e c x).wall x 0) atTop (𝓝 0) := by
  let a := e/(4*(100/c+4))
  have ap : 0 < a := by unfold a; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (scale_limit (a*e) (mul_pos ap p)) (.of_forall fun x => wall_nn _ _ _) ?_
  filter_upwards [height_limit p u q] with x h
  rw [wall,exp_le_exp]
  change a*_ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h ap.le]

def err (D : Data) := exp (100/D.e) * (D.wall D.N 0 + D.toll 0 + D.margin)

theorem tend_err (p : 0 < e) (u : e ≤ 1/1000) (q : 0 < c) :
    Tendsto (fun x => (model e c x).err) atTop (𝓝 0) := by
  have a := (((wall_limit p u q).add (toll_limit p q)).add
    (margin_limit p q)).const_mul (exp (100/e))
  rw [_root_.add_zero,_root_.add_zero,mul_zero] at a
  exact a
