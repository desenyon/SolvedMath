module
public import L.Wings
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Set

def ret (d A : ℝ) := d*(1-d*A)
def ender (d q E : ℝ) := d*(q-d*E)

def line (A E : ℝ) (z : ℂ) := (A:ℂ)+(E:ℂ)*z
def raw (q A E B F : ℝ) (z : ℂ) :=
  1+(q:ℂ)*z + exp z * line A E z + exp (-z) * line B F z

theorem back_c (a f : ℝ) :
    Real.exp (-a)*(1-Real.exp (-a)*(Real.exp a*f/2)) =
      Real.exp (-a)*(2-f)/2 := by
  linear_combination -(Real.exp (-a)*f/2)*e_mul a

theorem back_d (a q f : ℝ) :
    Real.exp (-a)*(q-Real.exp (-a)*(Real.exp a*f/2)) =
      Real.exp (-a)*(2*q-f)/2 := by
  linear_combination -(Real.exp (-a)*f/2)*e_mul a

theorem raw_value (a q p s : ℝ) (ha : 0 < a) (hq : q=1/a) (z : ℂ) :
    let d := Real.exp (-a)
    let A := Real.exp a*(1-p-q*(s/2))/2
    let E := Real.exp a*(q*(1-p))/2
    raw q A E (ret d A) (ender d q E) z =
      (1+(q:ℂ)*z)*(1+sliceD s p (a+z)) := by
  have h : (q:ℂ)*a = 1 := by rw [hq];push_cast;exact one_div_mul_cancel (ofReal_ne_zero.mpr ha.ne')
  have he : (1+(q:ℂ)*z)*kernelZ (a+z) = q*sinh (a+z) := by
    rw [←kernelZ_sinh,←mul_assoc,mul_add,h]
  dsimp only [raw,line,ret,ender]
  rw [back_c,back_d,sliceD]
  push_cast
  rw [sinh,neg_add,exp_add,exp_add] at he
  simp only [sinh,cosh,neg_add,exp_add]
  linear_combination ((s:ℂ)/2)*he

variable {p b a : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
  (ha : 0 < a) (hma : meridian p b = a)
include hp hb ha hma

theorem raw_eq (z : ℂ) :
    let d := Real.exp (-a)
    let q := 1/a
    let A := first d q (b^2) (Real.cos b) (Real.sinc b)
    let E := next d q (Real.cos b) (Real.sinc b)
    raw q A E (ret d A) (ender d q E) z =
      (1+(q:ℂ)*z)*(1+sliceD (altitude p b) p (a+z)) := by
  have ht := meridian_eq hp (Ioo_subset_Icc_self hb)
  rw [hma] at ht
  have hs : altitude p b = cap a b := by rw [altitude,ite_eq_right hb.1.ne',hma]
  dsimp only
  rw [wing_first hb ha,wing_next hb ha,ht,hs]
  exact raw_value a _ p _ ha rfl z

theorem raw_rim :
    let d := Real.exp (-a)
    let q := 1/a
    let A := first d q (b^2) (Real.cos b) (Real.sinc b)
    let E := next d q (Real.cos b) (Real.sinc b)
    raw q A E (ret d A) (ender d q E) (b*I) = 0 := by
  have he := rim_null hp hb
  rw [rim,hma,posZ] at he
  dsimp only
  rw [raw_eq hp hb ha hma,he,mul_zero]
end Lag.Wide
