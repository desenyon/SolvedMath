module
public import L.Parcel
public import L.Inner
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Set Cert Filter Topology

def hor (p b l : ℝ) := 1+ratioQ p b*biasZ p b l
def adj (p b l : ℝ) := posZ (hor p b l) (b*l*(-ratioQ p b))
def magnitude (p b l : ℝ) :=
  hor p b l*hor p b l+b^2*l^2*ratioQ p b*ratioQ p b

theorem norm_id (p b l : ℝ) :
    (1+↑(ratioQ p b)*stepZ p b l)*adj p b l = ↑(magnitude p b l) := by
  unfold adj stepZ posZ magnitude hor
  push_cast
  linear_combination -((b:ℂ)*l*ratioQ p b)^2*I_sq

variable {p b l : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
  (ha : 3 < meridian p b) (hl : l ∈ Icc (0:ℝ) 1)
include hp hb ha hl

theorem hor_pos : 0 < hor p b l := by
  have hq : ratioQ p b ≤ 1 := (div_le_iff₀ (by linarith : 0 < meridian p b)).mpr (by linarith)
  have hq' : 0 < ratioQ p b := one_div_pos.mpr (by linarith)
  have hx : b^2 ≤ 10 := by
    have h := (sq_lt_sq₀ hb.1.le Real.pi_pos.le).mpr hb.2
    linarith [Pack.pi_limit]
  have h₁ : 0 ≤ 1-l^2 := sub_nonneg.mpr (pow_le_one₀ hl.1 hl.2)
  have he : ratioQ p b * (p*(1/16)*b^2*(1-l^2)) ≤ 1*(1/16)*10*1 := by
    have he := mul_le_mul_of_nonneg_left hp.2.le hq'.le
    rw [←mul_assoc,←mul_assoc,←mul_assoc]
    have hpq : ratioQ p b * p ≤ 1 := by linarith
    have h₃ := mul_le_mul_of_nonneg_right hpq (by norm_num : (0:ℝ) ≤ 1/16)
    have h₄ := (mul_le_mul_of_nonneg_right h₃ (sq_nonneg b)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
    exact (mul_le_mul_of_nonneg_right h₄ h₁).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg l)) (by norm_num : (0:ℝ) ≤ 1*(1/16)*10))
  unfold hor biasZ
  linarith

theorem mag_pos : 0 < magnitude p b l := by
  have he := hor_pos hp hb ha hl
  unfold magnitude
  rw [mul_assoc (b^2*l^2),←sq (ratioQ p b)]
  positivity

theorem wide_eq :
    packet (ratioQ p b) (fog p b) p b l * adj p b l / ↑(magnitude p b l) *
      multiplier p b l = fabric p l b := by
  have he := wings hp hb (by linarith) hl
  unfold leftWing rightWing at he
  rw [div_mul_eq_mul_div,div_eq_iff (ofReal_ne_zero.mpr (mag_pos hp hb ha hl).ne'),←norm_id]
  linear_combination -adj p b l*he

def peakJet (p x t : ℝ) (d q C S : DR) :=
  let w := xb x*D.fix t
  let re := D.fix 1+q*(tiltJet p x t).a
  let num := Cx.times w (parcel p x t d q C S) (Cx.mk re (-q))
  Cx.times w (Cx.over num (re*re+w*q*q)) (frame p x t)

theorem peak_mark :
    MarkC b l (peakJet p (b^2) (l^2) (dJet p b) (qJet p b) (cosD (b^2)) (sinD (b^2)))
      (fabric p l) := by
  have ha' : 0 < meridian p b := by linarith
  have hq := (hill_marks hp hb ha').1
  have hh := (Mark.const b 1).add (hq.mul
    (((Mark.const b (p*(1/16))).neg.mul (xb_mark b)).mul (Mark.const b (1-l^2))))
  have hm := (hh.mul hh).add ((((xb_mark b).mul (Mark.const b (l^2))).mul hq).mul hq)
  have hn := (parcel_mark hp hb ha' l).mul (hh.blend l hq.neg)
  have he := (hn.over hm (hm.1.symm.trans_ne (mag_pos hp hb ha hl).ne')).mul (frame_mark p b l)
  rw [←watt_eq b l] at he
  refine he.congr ?_
  have hc := (meridian_deriv hp hb).continuousAt
  filter_upwards [Ioo_mem_nhds hb.1 hb.2,hc.eventually (lt_mem_nhds ha)] with y hy hh
  exact wide_eq hp hy hh hl
end Lag.Wide
