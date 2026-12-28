module
public import E.Induct

@[expose] public section
noncomputable section
namespace Expo.Data
open Filter Real
open scoped Classical Topology

def model (e c x : ℝ) : Data :=
  ⟨e,c,log x,x,(1+100*e)*log x/x,16/e^2*log x,e/(4*(100/c+4)),100/c,
    exp (-(e^2/2*log x)),exp (-(e*log x))⟩

variable {e c x : ℝ}

theorem logpow (n : ℕ) : Tendsto (fun x => log x ^ n / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

theorem scale_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x => exp (-(a*log x))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_log_atTop.const_mul_atTop ha)

theorem product_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x => exp (-(a*log x))*log x) atTop (𝓝 0) := by
  have u := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_log_atTop.const_mul_atTop ha)).div_const a
  rw [zero_div] at u
  apply u.congr'
  filter_upwards with x
  simp only [Function.comp_apply,pow_one]
  field_simp

theorem same_tail (e : ℝ) (p : 0 < e) (x : ℝ) (q : 0 < x) :
    exp (-(e^2/8)*(16/e^2*log x)) = 1/x^2 := by
  rw [show -(e^2/8)*(16/e^2*log x) = -(2*log x) by field_simp; ring,
    exp_neg,one_div,two_mul,exp_add,exp_log q,pow_two]

theorem in_range (p : 0 < e) (u : e ≤ 1/1000) (q : 0 < c) (v : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, Ready (model e c x) ∧ (model e c x).safe := by
  have w := (logpow 2).const_mul (2*(1+100*e)*(16/e^2))
  have y := (logpow 2).const_mul (4*(1+e)*(1+100*e))
  rw [mul_zero] at w y
  have r := scale_limit (e^2/2) (by positivity)
  have a := tendsto_log_atTop.const_mul_atTop (show 0 < 16/e^2 by positivity)
  have t := tendsto_log_atTop.const_mul_atTop (show 0 < e^3*(1+100*e) by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_id.const_mul_atTop p).eventually (eventually_ge_atTop 4),
    w.eventually_le_const zero_lt_one, t.eventually (eventually_ge_atTop 4),
    a.eventually (eventually_ge_atTop 4),(a.const_mul_atTop p).eventually (eventually_ge_atTop 1),
    r.eventually_le_const (show 0 < e/4 by positivity),
    y.eventually_le_const (show 0 < e/2 by positivity)] with x hx b f g j k l m z
  have X : 0 < x := by linarith
  have d := log_pos hx
  refine ⟨⟨p,u,q,v,b,hx.le,f,?_,?_,?_,k,l,(same_tail e p x X).le,
    (exp_pos _).le,m,?_,(exp_pos _).le,?_,?_,?_,?_⟩,?_⟩
  · change 0 < (1+100*e)*log x/x
    positivity
  · simp only [model]
    exact le_trans (le_of_eq (by ring)) g
  · simp only [model]
    refine j.trans_eq ?_
    field_simp
  · simp only [model,faded,exp_le_exp]
    rw [show ((1+100*e)*log x/x)*e*(e*x)=(1+100*e)*(e^2*log x) by field_simp]
    have h : 1/2 ≤ (1-e)*(1+100*e) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ e^2*log x by positivity)]
  · simp only [model,faded]
    rw [show (1+100*e)*log x/x*((1-e)*x)=(1+100*e)*log x*(1-e) by field_simp,
      ← exp_log X,log_exp,← exp_sub,exp_le_exp]
    have h : 1+e ≤ (1-e)^2*(1+100*e) := by
      linarith only [p,mul_le_mul_of_nonneg_left u p.le,pow_nonneg p.le 3]
    linarith only [mul_le_mul_of_nonneg_right h d.le]
  · simp only [model]; positivity
  · simp only [model]; exact (mul_div_cancel₀ _ q.ne').symm.le
  · simp only [model]; exact le_of_eq (by field_simp)
  simp only [safe,temp,model]
  exact le_trans (le_of_eq (by ring)) z
