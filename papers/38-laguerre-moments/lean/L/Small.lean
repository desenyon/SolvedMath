module
public import L.Compare
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex Divided Lift Set Filter Topology

def uc (u x : ℝ) : DR := ⟨u,uD u x⟩
def jc (u x : ℝ) : DR := ⟨alpha u x,jD u x⟩
def rc (u x : ℝ) : DR := ⟨beta u x,rD u x⟩
def kc (u x : ℝ) := jc u x * D.fix (1/16)
def cc (u x t : ℝ) := D.fix 1 - kc u x * span x t

def residualJet (u x c w j r : DR) : CR :=
  let y := run u.v x.v c.v w.v j.v r.v
  let z := response u.v x.v c.v w.v j.v r.v u.w x.w c.w w.w j.w r.w
  ⟨⟨y.2.1,z.2.1⟩,⟨y.2.2,z.2.2⟩⟩

def stripJet (u x t : ℝ) := residualJet (uc u x) (xb x) (cc u x t)
    (xb x * D.fix t) (jc u x) (rc u x)
def factorJet (u x t : ℝ) : CR :=
  ⟨D.fix 1 + uc u x * kc u x * kc u x * span x t,-(jc u x * D.fix (1/8))⟩
def smallJet (u x t : ℝ) :=
  Cx.times (axis u x t (rho u x)) (factorJet u x t) (stripJet u x t)

theorem residual_mark {u x c w j r : DR} {U X C W J R : ℝ → ℝ} {b : ℝ}
    (hu : Mark b u U) (hx : Mark b x X) (hc : Mark b c C)
    (hw : Mark b w W) (hj : Mark b j J) (hr : Mark b r R) :
    Mark b (residualJet u x c w j r).a (fun y => (run (U y) (X y) (C y) (W y) (J y) (R y)).2.1) ∧
    Mark b (residualJet u x c w j r).b (fun y => (run (U y) (X y) (C y) (W y) (J y) (R y)).2.2) := by
  have ht := run_rate hu.2 hx.2 hc.2 hw.2 hj.2 hr.2
  rw [hu.1,hx.1,hc.1,hw.1,hj.1,hr.1] at ht
  obtain ⟨h₁,h₂⟩ := split_rate (split_rate ht).2
  refine ⟨⟨?_,h₁⟩,⟨?_,h₂⟩⟩ <;> simp only [hu.1,hx.1,hc.1,hw.1,hj.1,hr.1,residualJet]

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi) (l : ℝ)

include hp hb
theorem finite_marks :
    let m := meridian p
    let u := m b^2
    let x := b^2
    Mark b (sb (m b) (rho u x)) m ∧
    Mark b (uc u x) (fun y => m y^2) ∧
    Mark b (jc u x) (fun y => alpha (m y^2) (y^2)) ∧
    Mark b (rc u x) (fun y => beta (m y^2) (y^2)) := by
  obtain ⟨hu,hj,hr⟩ := meridian_rates hp hb
  have hm := meridian_deriv hp hb
  rw [bend_eq hp hb,mul_assoc] at hm
  exact ⟨⟨rfl,hm⟩,⟨rfl,hu⟩,⟨rfl,hj⟩,⟨rfl,hr⟩⟩

theorem small_mark :
    let a := meridian p b
    let u := a^2
    let x := b^2
    MarkC b l (raise (sb a (rho u x)) (smallJet u x (l^2))) (fabric p l) := by
  intro a u x
  obtain ⟨ha,hu,hj,hr⟩ := finite_marks hp hb
  have hk := hj.mul (Mark.const b (1/16))
  have hsp := span_mark b l
  have hc := (Mark.const b 1).sub (hk.mul hsp)
  obtain ⟨hP,hQ⟩ := residual_mark hu (xb_mark b) hc
    ((xb_mark b).mul (Mark.const b (l^2))) hj hr
  have hz := (Mark.const b 1).add (((hu.mul hk).mul hk).mul hsp)
  have hg := (hj.mul (Mark.const b (1/8))).neg
  rw [smallJet,←rise_mul]
  refine ((hz.blend l (ha.mul hg)).mul (hP.blend l (ha.mul hQ))).congr ?_
  filter_upwards with y
  let A := meridian p y
  let J := alpha (A^2) (y^2)
  let R := beta (A^2) (y^2)
  let Y := residual A y l J R
  have he : run (A^2) (y^2) (1-J*(1/16)*(y^2*(1-l^2))) (y^2*l^2) J R = Y := by
    unfold Y Lift.residual;rw [mul_pow];congr 1;ring
  unfold fabric shape
  rw [he]
  unfold posZ pitch
  simp only [Y,A,J,R]
  push_cast
  congr 1 <;> ring
end Lag.Cert
