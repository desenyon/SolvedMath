module
public import L.Skew
public import L.Factors
@[expose] public section
noncomputable section
namespace Lag.Wide
open Real Set Cert Pack Divided Filter Topology

def cosD (x : ℝ) := (abc 0 0 0 (xb x) false 0).1
def sinD (x : ℝ) := waveS 0 (xb x)
def dropS (b : ℝ) := -(sinD (b^2)).w
def baseW (q d C S : ℝ) :=
  q*(2*d-C*(1+d*d)-S*shade d C)+S*(1-d*d)
def rateW (p q d C S T : ℝ) := (T-q*p*S)*shade d C/baseW q d C S
def fall (p b : ℝ) :=
  rateW p (ratioQ p b) (fog p b) (cos b) (sinc b) (dropS b)

theorem circle_marks {b : ℝ} (hb : 0 < b) :
    Mark b (cosD (b^2)) cos ∧ Mark b (sinD (b^2)) sinc := by
  have step (c r : ℝ) :
      HasDerivAt (fun y => (solve 0 0 0 (y^2) c r).1)
        (b*(dir 0 (b^2) c r 0 2).1) b := by
    have hv : HasDerivAt (fun y : ℝ => y^2) (b*2) b := by
      simpa [mul_comm] using! (hasDerivAt_id' b).pow 2
    have hd := (split_rate (dir_rate (hasDerivAt_const b (0:ℝ)) hv c r)).1
    have he : dir 0 (b^2) c r 0 (b*2) = b • dir 0 (b^2) c r 0 2 := by
      unfold dir solveD
      have hh : delta 0 0 0 (b*2) = b • delta 0 0 0 2 := by
        simpa using delta_combo b 0 0 2 0 0
      rw [hh,Layers.rate,map_smul]
      rfl
    rw [he] at hd
    exact hd
  have hc : (fun y => (solve 0 0 0 (y^2) 1 0).1) =ᶠ[𝓝 b] cos := by
    filter_upwards [lt_mem_nhds hb] with y hy using (low 0 hy).1
  have hs : (fun y => (solve 0 0 0 (y^2) 0 1).1) =ᶠ[𝓝 b] sinc := by
    filter_upwards [lt_mem_nhds hb] with y hy using (low 0 hy).2
  have hm := (step 1 0).congr_of_eventuallyEq hc.symm
  have hn := (step 0 1).congr_of_eventuallyEq hs.symm
  unfold cosD abc
  rw [back_zero]
  exact ⟨⟨(low 0 hb).1.symm,hm⟩,⟨(low 0 hb).2.symm,hn⟩⟩

variable {p b a : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π)
  (ha : 0 < a) (hma : meridian p b = a)

theorem core_product {a b : ℝ} :
    shade (exp (-a)) (cos b)*cosh a -
      (1-exp (-a)*exp (-a)-2*(a*exp (-a))*sinc b)*sinh a =
    2*exp (-a)-cos b*(1+exp (-a)*exp (-a))+a*sinc b*(1-exp (-a)*exp (-a)) := by
  unfold shade
  have h := e_cos a
  have k := e_sin a
  have hi : cosh a - sinh a = exp (-a) := by rw [cosh_eq,sinh_eq];ring
  have hj : cosh a + sinh a = exp a := by rw [cosh_eq,sinh_eq];ring
  linear_combination hi + exp (-a)^2*hj + exp (-a)*e_mul a - cos b*h + a*sinc b*k

include hb
theorem base_pos (a : ℝ) :
    0 < cosh a - sinc b - absc a b*sinh a := by
  have hg := strip_gap_pos a (Ioo_subset_Ioc_self hb)
  have h := rateA_pos a (Ioo_subset_Ioc_self hb)
  have e : cosh a - sinc b - absc a b*sinh a = rateA a b * gap a b := by
    unfold rateA absc
    field_simp
  rw [e];exact mul_pos h hg

theorem base_formula (a : ℝ) (ha : 0 < a) :
    baseW (1/a) (exp (-a)) (cos b) (sinc b) =
      (1/a)*shade (exp (-a)) (cos b)*(cosh a-sinc b-absc a b*sinh a) := by
  have h := heart_eq hb a
  unfold heart at h
  have he := (div_eq_iff (shine hb a).ne').mp h
  unfold baseW
  field_simp
  linear_combination -core_product (a:=a) (b:=b) - sinh a*he
end Lag.Wide
