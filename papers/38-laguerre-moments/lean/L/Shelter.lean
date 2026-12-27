module
public import L.CliffProof
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
namespace Lag.Wide
open Real Set Pack

theorem tiny_exp {a : ℝ} (ha : 32 ≤ a) :
    0 < exp (-a) ∧ a*exp (-a) ≤ 1/274877906944 := by
  have he : (27/10:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = (↑(32:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  have h₁ := Real.add_one_le_exp (a-32)
  have h₂ := mul_le_mul he h₁ (by linarith) (exp_pos _).le
  rw [←exp_add,add_sub_cancel] at h₂
  refine ⟨exp_pos _,?_⟩
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

theorem shelter {q d C S T p : ℝ} (hq : q ∈ Icc (0:ℝ) (1/32))
    (hd : d ∈ Icc (0:ℝ) (1/32)) (hc : |C| ≤ 1) (hs : S ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Ioo (-1) 1) (ht : 1/16 < T) (hr : C+9*T < 20*S)
    (hv : 0 < shade d C) (hb : 0 < baseW q d C S) :
    q*rateW p q d C S T ∈ Icc (0:ℝ) (1/8) := by
  have ho := hq.1
  have hj := hd.1
  have hl := hs.1
  have h₁ : -S ≤ p*S ∧ p*S ≤ S := by
    constructor <;> nlinarith [hp.1,hp.2]
  have h₂ : 0 ≤ T-q*p*S := by
    rw [mul_assoc]
    have hi := mul_le_mul_of_nonneg_left (h₁.2.trans hs.2) ho
    linarith [hq.2]
  have h₃ : shade d C ≤ 9/8 := by
    unfold shade
    nlinarith [hd.2,(abs_le.mp hc).1]
  have h₄ : 8*((T-q*p*S)*shade d C) ≤ -C+21*S := by
    have hm := mul_le_mul_of_nonneg_left h₃ h₂
    have hi := mul_le_mul_of_nonneg_left h₁.1 ho
    have he := mul_le_mul_of_nonneg_right hq.2 hl
    linarith
  have h₅ : -C-2*S ≤ 2*d-C*(1+d*d)-S*shade d C := by
    have he : C*(d*d) ≤ d*d := by nlinarith [(abs_le.mp hc).2,sq_nonneg d]
    nlinarith [mul_le_mul_of_nonneg_left h₃ hl,hd.2]
  have h₆ : 23*q ≤ 1-d*d := by nlinarith [hd.2,hq.2]
  have h₇ : q*(-C+21*S) ≤ baseW q d C S := by
    unfold baseW
    linarith [mul_le_mul_of_nonneg_left h₅ ho,mul_le_mul_of_nonneg_left h₆ hl]
  unfold rateW
  refine ⟨mul_nonneg ho (div_nonneg (mul_nonneg h₂ hv.le) hb.le),?_⟩
  rw [←mul_div_assoc,div_le_div_iff₀ hb (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h₄ ho]

theorem fall_bounds {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π)
    (ha : 32 ≤ meridian p b) :
    ratioQ p b*fall p b ∈ Icc (0:ℝ) (1/8) := by
  have h := tiny_exp ha
  have hw : 0 < meridian p b := by linarith
  have he : 0 < baseW (ratioQ p b) (fog p b) (cos b) (sinc b) := by
    rw [ratioQ,fog,base_formula hb _ hw]
    exact mul_pos (mul_pos (one_div_pos.mpr hw) (shine hb _)) (base_pos hb _)
  obtain ⟨ht,hr⟩ := slope_good hb
  apply shelter _ _ (abs_cos_le_one b) _ hp ht hr (shine hb _) he
  · exact ⟨(one_div_pos.mpr hw).le,one_div_le_one_div_of_le (by norm_num) ha⟩
  · exact ⟨h.1.le,by nlinarith [h.1,h.2]⟩
  refine ⟨?_,(sinc_lt hb.1).le⟩
  rw [sinc_of_ne_zero hb.1.ne']
  exact div_nonneg (sin_pos_of_pos_of_lt_pi hb.1 hb.2).le hb.1.le
end Lag.Wide
