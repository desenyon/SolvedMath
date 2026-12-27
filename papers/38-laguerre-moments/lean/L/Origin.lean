module
public import L.Inner
@[expose] public section
noncomputable section
namespace Lag.Cert
open Real Divided Lift

def leftAt (u x t : ℝ) := (smallJet u x t).a.v
def rightAt (u x t : ℝ) := (complement x t (smallJet u x t)).a.v
def realAt (u x t : ℝ) := (finish u x t (rho u x) (smallJet u x t)).a.v
def costAt (u x t : ℝ) := lowV u x+5/2*t*(1-t)

theorem base_formula (c j y : ℝ) :
    1+Real.cos y = (π^2-y^2)*(run 0 (π^2) c (y^2) j 0).2.1 := by
  have h : 1 + sliceD (2*0) (0*j) (posZ 0 π) = 0 := by
    simp [sliceD,posZ,Complex.cosh_mul_I,←Complex.ofReal_cos]
  have he := residue 0 π c y j 0 Real.pi_pos h
    (δ:=(y:ℂ)*Complex.I) (by simp [mul_comm])
  apply Complex.ofReal_injective
  simp [sliceD,Complex.cosh_mul_I,←Complex.ofReal_cos,mul_pow] at he
  push_cast
  rw [←Complex.ofReal_cos] at *
  linear_combination he

theorem at_pi (j : ℝ) : (run 0 (π^2) 1 (π^2) j 0).2.1 = 0 := by
  have hh (x : ℝ) : HasDerivAt (fun _ : ℝ => x) ((1:ℝ)*0) π := by
    simpa using hasDerivAt_const π x
  have hy : HasDerivAt (fun y : ℝ => y^2) (1*(2*π)) π := by
    simpa using! (hasDerivAt_id' π).pow 2
  have hr := (split_rate (split_rate (run_rate (hh 0) (hh (π^2)) (hh 1)
    hy (hh j) (hh 0))).2).1
  have ha := ((hh (π^2)).sub hy).mul hr
  have hc := (hh 1).add (Real.hasDerivAt_cos π)
  change HasDerivAt (fun y => 1+Real.cos y) _ _ at hc
  rw [show (fun y => 1+Real.cos y) =
    fun y => (π^2-y^2)*(run 0 (π^2) 1 (y^2) j 0).2.1 from funext (base_formula 1 j)] at hc
  have hw := hc.unique ha
  simp [Real.pi_ne_zero] at hw;exact hw

theorem left_zero (t : ℝ) :
    leftAt 0 (π^2) t =
      (run 0 (π^2) (1-alpha 0 (π^2)*(1/16)*(π^2*(1-t))) (π^2*t) (alpha 0 (π^2)) 0).2.1 := by
  have hy : beta 0 (π^2) = 0 := by
    rw [beta,(low _ Real.pi_pos).2,Real.sinc_of_ne_zero Real.pi_ne_zero];simp
  simp only [leftAt,smallJet,Cx.times,factorJet,stripJet,axis,uc,residualJet,kc,jc,xb,rc,cc,
    span,D.mul_v,D.add_v,D.sub_v,D.fix_v,mul_zero,zero_mul,add_zero,sub_zero,one_mul,hy]

theorem upper_zero : leftAt 0 (π^2) 1 = 0 := by simpa [left_zero] using at_pi (alpha 0 (π^2))

theorem lower_zero : rightAt 0 (π^2) 0 = 0 := by
  change 2 - π^2*(1-0)*leftAt 0 (π^2) 0 = 0
  rw [left_zero,mul_zero,sub_zero,mul_one]
  have h := base_formula (1-alpha 0 (π^2)*(1/16)*π^2) (alpha 0 (π^2)) 0
  apply sub_eq_zero.mpr
  norm_num at h
  exact h

theorem real_zero (t : ℝ) : realAt 0 (π^2) t = leftAt 0 (π^2) t * rightAt 0 (π^2) t := by
  simp [realAt,finish,Cx.times,axis,leftAt,rightAt]

theorem cost_zero (t : ℝ) : costAt 0 (π^2) t = 5/2*t*(1-t) := by
  rw [costAt,lowV,(low _ Real.pi_pos).2,Real.sinc_of_ne_zero Real.pi_ne_zero];simp
end Lag.Cert
