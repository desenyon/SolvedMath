module
public import L.Mark
@[expose] public section
namespace Lag.Cert
variable {R : Type}
@[simp] theorem D.mul_v [Add R] [Mul R] (x y : D R) : (x*y).v=x.v*y.v := rfl
@[simp] theorem D.mul_w [Add R] [Mul R] (x y : D R) : (x*y).w=x.w*y.v+x.v*y.w := rfl
@[simp] theorem D.add_v [Add R] (x y : D R) : (x+y).v=x.v+y.v := rfl
@[simp] theorem D.add_w [Add R] (x y : D R) : (x+y).w=x.w+y.w := rfl
@[simp] theorem D.sub_v [Sub R] (x y : D R) : (x-y).v=x.v-y.v := rfl
@[simp] theorem D.sub_w [Sub R] (x y : D R) : (x-y).w=x.w-y.w := rfl
@[simp] theorem D.neg_v [Neg R] (x : D R) : (-x).v= -x.v := rfl
@[simp] theorem D.neg_w [Neg R] (x : D R) : (-x).w= -x.w := rfl
@[simp] theorem D.zero_v [Zero R] : (0:D R).v = 0 := rfl
@[simp] theorem D.zero_w [Zero R] : (0:D R).w = 0 := rfl
@[simp] theorem D.fix_v [Zero R] (x : R) : (D.fix x).v=x := rfl
@[simp] theorem D.fix_w [Zero R] (x : R) : (D.fix x).w=0 := rfl
@[simp] theorem Cx.sub_a [Sub R] (x y : Cx R) : (x-y).a=x.a-y.a := rfl
@[simp] theorem Cx.sub_b [Sub R] (x y : Cx R) : (x-y).b=x.b-y.b := rfl
@[simp] theorem Cx.add_a [Add R] (x y : Cx R) : (x+y).a=x.a+y.a := rfl
@[simp] theorem Cx.add_b [Add R] (x y : Cx R) : (x+y).b=x.b+y.b := rfl

noncomputable section
open Complex
namespace MarkC
variable {b l : ℝ} {z w : CR} {r : DR} {f g : ℝ → ℂ} {u : ℝ → ℝ}
theorem real (l : ℝ) (h : Mark b r u) :
    MarkC b l (.real r) (fun y => (u y:ℂ)) := by
  refine ⟨by simp [Cx.real,point,posZ,h.1],?_⟩
  simpa [speedZ,Cx.real,posZ] using! h.2.ofReal_comp

theorem sub (hz : MarkC b l z f) (hw : MarkC b l w g) :
    MarkC b l (z-w) (fun t => f t - g t) := by
  constructor
  · simp only [hz.1,hw.1,point]
    apply Complex.ext <;> simp;ring
  convert hz.2.sub hw.2 using 1
  apply Complex.ext <;> simp [speedZ] <;> ring

theorem add (hz : MarkC b l z f) (hw : MarkC b l w g) :
    MarkC b l (z+w) (fun t => f t + g t) := by
  constructor
  · simp only [hz.1,hw.1,point]
    apply Complex.ext <;> simp;ring
  convert hz.2.add hw.2 using 1
  apply Complex.ext <;> simp [speedZ] <;> ring

theorem mul (hz : MarkC b l z f) (hw : MarkC b l w g) :
    MarkC b l (Cx.times (watt b l) z w) (fun t => f t * g t) := by
  constructor
  · simp only [hz.1,hw.1]
    apply Complex.ext <;> simp [point,Cx.times,watt] <;> ring
  have hh := hz.2.mul hw.2
  rw [hz.1,hw.1] at hh
  convert hh using 1
  apply Complex.ext <;> simp [speedZ,point,Cx.times,watt] <;> ring

theorem act (hu : Mark b r u) (hz : MarkC b l z f) :
    MarkC b l (Cx.act r z) (fun t => (u t:ℂ) * f t) := by
  constructor
  · simp only [hu.1,hz.1]
    apply Complex.ext <;> simp [point,Cx.act];ring
  have hh := hu.2.ofReal_comp.mul hz.2
  simp only [hu.1,hz.1] at hh
  convert hh using 1
  apply Complex.ext <;> simp [speedZ,point,Cx.act] <;> ring

theorem congr (hz : MarkC b l z f) (h : f =ᶠ[nhds b] g) : MarkC b l z g :=
  ⟨h.self_of_nhds.symm.trans hz.1,hz.2.congr_of_eventuallyEq h.symm⟩

end MarkC
end
end Lag.Cert
