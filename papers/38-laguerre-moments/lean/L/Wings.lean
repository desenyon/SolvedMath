module
public import L.CompactRule
@[expose] public section
noncomputable section
namespace Lag.Wide
open Real Set

def shade (d C : ℝ) := 1+d*d-2*d*C
def heart (d ad C S : ℝ) := (1-d*d-2*ad*S)/shade d C
def first (d q x C S : ℝ) := (d-C-q*x*S)/shade d C
def next (d q C S : ℝ) := (q*(d-C)+S)/shade d C

theorem e_mul (a : ℝ) : exp (-a)*exp a = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
theorem e_cos (a : ℝ) : 2*exp (-a)*cosh a = 1+exp (-a)*exp (-a) := by
  rw [cosh_eq];linear_combination e_mul a
theorem e_sin (a : ℝ) : 2*exp (-a)*sinh a = 1-exp (-a)*exp (-a) := by
  rw [sinh_eq];linear_combination e_mul a
theorem shade_eq (a b : ℝ) : shade (exp (-a)) (cos b) = 2*exp (-a)*gap a b := by
  unfold shade gap
  linear_combination -(e_cos a)

variable {a b : ℝ} (hb : b ∈ Ioo 0 π) (ha : 0 < a)
include hb

theorem shine (a : ℝ) : 0 < shade (exp (-a)) (cos b) := by
  rw [shade_eq]
  exact mul_pos (by positivity) (strip_gap_pos a (Ioo_subset_Ioc_self hb))

theorem heart_eq (a : ℝ) :
    heart (exp (-a)) (a*exp (-a)) (cos b) (sinc b) = absc a b := by
  have hg := strip_gap_pos a (Ioo_subset_Ioc_self hb)
  rw [heart,shade_eq,absc,←e_sin]
  field_simp

include ha
theorem wing_first :
    first (exp (-a)) (1/a) (b^2) (cos b) (sinc b) =
      exp a * (1-absc a b-(1/a)*(cap a b/2))/2 := by
  have hg := strip_gap_pos a (Ioo_subset_Ioc_self hb)
  rw [first,shade_eq,absc,cap,exp_neg]
  have he : cosh a-sinh a = (exp a)⁻¹ := by rw [cosh_eq,sinh_eq,exp_neg];ring
  field_simp
  unfold gap
  have hid : (cosh a-sinh a)*exp a=1 := by rw [he,inv_mul_cancel₀ (exp_pos _).ne']
  linear_combination -a * hid

theorem wing_next :
    next (exp (-a)) (1/a) (cos b) (sinc b) =
      exp a * ((1/a)*(1-absc a b))/2 := by
  have hg := strip_gap_pos a (Ioo_subset_Ioc_self hb)
  rw [next,shade_eq,absc,exp_neg]
  field_simp
  unfold gap
  have he : cosh a-sinh a = (exp a)⁻¹ := by rw [cosh_eq,sinh_eq,exp_neg];ring
  have hid : (cosh a-sinh a)*exp a=1 := by rw [he,inv_mul_cancel₀ (exp_pos _).ne']
  linear_combination -hid
end Lag.Wide
