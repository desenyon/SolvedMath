module
public import L.Iterate
public import L.Endpoint
@[expose] public section
noncomputable section
namespace Lag
open Real Set MeasureTheory

theorem mix_pate (m k : ℕ) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    mix m d (c+m*d) 0 k = c⁻¹ * pate (shifted m 1 (2*d/c)) k := by
  rw [mix,pate_integral]
  have h := integral_comp_mul_left_Ioi (fun x => exp (-x)*laguerre k (-(2*d/c*x))^m) 0 hc
  rw [mul_zero,smul_eq_mul] at h
  rw [←h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [mode,wave,mul_zero,zero_mul,bes_zero,mul_one,mul_pow,←exp_nat_mul,
    ←mul_assoc,←exp_add,div_mul_cancel₀ _ hc.ne']
  rw [show -((c+m*d)*t) + m * d * t = -(c*t) by ring]

variable {μ : Measure Packet} [IsFiniteMeasure μ]

theorem Joint.interior (h : Joint μ) (m : ℕ) : Interior m := by
  intro q hq
  by_cases h0 : q = 0
  · subst q
    have e : pate (shifted m 1 0) = atom 1 := by
      funext k
      simpa [pate_integral,atom,laguerre,bin,zero_pow_eq,ite_div] using exp_fac 0
    rw [e]
    exact atom_good _ zero_le_one
  obtain ⟨d,hd,hc,ha⟩ : ∃ d : ℝ, d^2=1 ∧ 0 < 2*d/q ∧ m < 2*d/q+m*d := by
    rcases lt_or_gt_of_ne h0 with hn|hp
    · refine ⟨-1,by norm_num,div_pos_of_neg_of_neg (by norm_num) hn,?_⟩
      rw [←sub_lt_iff_lt_add,lt_div_iff_of_neg hn]
      nlinarith
    · refine ⟨1,by norm_num,by positivity,?_⟩
      have hr : 0 < 2*(1:ℝ)/q := by positivity
      linarith
  have hd0 : d ≠ 0 := by intro he; rw [he] at hd; norm_num at hd
  convert (h.mixed hd m ha le_rfl).scalar _ hc.le using 1
  ext k
  rw [mix_pate m k d hc,mul_inv_cancel_left₀ hc.ne',
    show 2*d/(2*d/q) = q by field_simp]

end Lag
