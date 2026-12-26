module
public import AF.Scalar

@[expose] public section
noncomputable section
namespace AF
open Real
variable {a b c d u v K : ℝ}

theorem am_pair (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (hb : 0 < b) (hc : 0 < c) :
    u*(log b-log u)+v*(log c-log v) ≤ log (b+c) := by
  have h : 0 < b+c := by positivity
  have hx := log_le_sub_one_of_pos (show 0 < b/(u*(b+c)) by positivity)
  have hy := log_le_sub_one_of_pos (show 0 < c/(v*(b+c)) by positivity)
  rw [log_div hb.ne' (by positivity), log_mul hu.ne' h.ne'] at hx
  rw [log_div hc.ne' (by positivity), log_mul hv.ne' h.ne'] at hy
  have he : u*(b/(u*(b+c))-1)+v*(c/(v*(b+c))-1)=0 := by
    rw [mul_sub,mul_sub,mul_one,mul_one,← mul_div_assoc,← mul_div_assoc]
    rw [mul_div_mul_left _ _ hu.ne',mul_div_mul_left _ _ hv.ne']
    rw [sub_add_sub_comm,← add_div,hs,div_self h.ne',sub_self]
  linarith only [mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hv.le,
    he,congrArg (fun r => r * log (b+c)) hs]

theorem pair_positive (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (had : a*d ≤ b*c)
    (h : ∀ x y : ℝ, 0 < x → 0 < y →
      exp (K+u*log x+v*log y) ≤ a+b*x+c*y+d*x*y) :
    exp (K+u*log u+v*log v) ≤ b+c := by
  let x := a*u/(b*v)
  let y := a*v/(c*u)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hl : d*x*y ≤ a := by
    calc
      _ = (a*d)/(b*c)*a := by unfold x y; field_simp
      _ ≤ a := mul_le_of_le_one_left ha.le ((div_le_one (by positivity)).mpr had)
  have he : a+b*x+c*y+a = a/(u*v) := by
    unfold x y
    field_simp
    linear_combination ( u+v+1)*hs
  have hh := log_le_log (exp_pos _) ((h x y hx hy).trans
    (show a+b*x+c*y+d*x*y ≤ a/(u*v) from (add_le_add_right hl _).trans_eq he))
  rw [log_exp,log_div ha.ne' (by positivity),log_mul hu.ne' hv.ne'] at hh
  unfold x y at hh
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul ha.ne' hu.ne', log_mul ha.ne' hv.ne', log_mul hb.ne' hv.ne', log_mul hc.ne' hu.ne'] at hh
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp]
  apply le_trans _ (am_pair hu hv hs hb hc)
  linarith only [hh,congrArg (fun r => r*(log a - log u - log v)) hs]

theorem pair_cost (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (had : a*d ≤ b*c)
    (h : ∀ x y : ℝ, 0 < x → 0 < y →
      exp (K+u*log x+v*log y) ≤ a+b*x+c*y+d*x*y) :
    exp (K+u*log u+v*log v) ≤ b+c := by
  by_contra! hh
  let e := (exp (K+u*log u+v*log v)-(b+c))/4
  have he : 0 < e := by unfold e; linarith
  let g := e^2/(d+1)
  have hg : 0 < g := by unfold g; positivity
  have he' : g * d ≤ e^2 := by
    have h₁ : g*(d+1)=e^2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have h₁ : (a+g)*d ≤ (b+e)*(c+e) := by nlinarith
  have h₂ := pair_positive (K:=K) hu hv hs (by positivity : 0 < a+g)
    (by positivity) (by positivity) h₁ (fun x y hx hy => (h x y hx hy).trans (by nlinarith))
  unfold e at h₂
  linarith
