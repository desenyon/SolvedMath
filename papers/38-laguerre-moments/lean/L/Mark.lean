module
public import L.Sensitivity
public import L.Fabric
@[expose] public section
namespace Lag.Cert

structure D (R : Type) where
  v : R
  w : R

structure Cx (R : Type) where
  a : R
  b : R

variable {R : Type}
namespace D
instance [Add R] : Add (D R) := ⟨fun a b => ⟨a.v+b.v,a.w+b.w⟩⟩
instance [Sub R] : Sub (D R) := ⟨fun a b => ⟨a.v-b.v,a.w-b.w⟩⟩
instance [Neg R] : Neg (D R) := ⟨fun a => ⟨-a.v,-a.w⟩⟩
instance [Mul R] [Add R] : Mul (D R) := ⟨fun a b => ⟨a.v*b.v,a.w*b.v+a.v*b.w⟩⟩
instance [Mul R] [Sub R] [Div R] : Div (D R) := ⟨fun a b =>
  let z := a.v/b.v
  ⟨z,(a.w-z*b.w)/b.v⟩⟩
instance [Zero R] : Zero (D R) := ⟨⟨0,0⟩⟩
def fix [Zero R] (v : R) : D R := ⟨v,0⟩
instance [Zero R] [One R] : One (D R) := ⟨fix 1⟩
end D

namespace Cx
instance [Add R] : Add (Cx R) := ⟨fun a b => ⟨a.a+b.a,a.b+b.b⟩⟩
instance [Sub R] : Sub (Cx R) := ⟨fun a b => ⟨a.a-b.a,a.b-b.b⟩⟩
instance [Neg R] : Neg (Cx R) := ⟨fun a => ⟨-a.a,-a.b⟩⟩
def real [Zero R] (a : R) : Cx R := ⟨a,0⟩
def act [Mul R] (c : R) (z : Cx R) : Cx R := ⟨c*z.a,c*z.b⟩
def times [Mul R] [Sub R] [Add R] (k : R) (z w : Cx R) : Cx R :=
  ⟨z.a*w.a-k*z.b*w.b,z.b*w.a+z.a*w.b⟩
def over [Div R] (z : Cx R) (c : R) : Cx R := ⟨z.a/c,z.b/c⟩
end Cx

noncomputable section
open Complex
abbrev DR := D ℝ
abbrev CR := Cx DR
def watt (b l : ℝ) : DR := ⟨b^2*l^2,2*l^2⟩

def Mark (b : ℝ) (x : DR) (f : ℝ → ℝ) := f b = x.v ∧ HasDerivAt f (b*x.w) b
def point (b l : ℝ) (z : CR) := posZ z.a.v (b*l*z.b.v)
def speedZ (b l : ℝ) (z : CR) := posZ (b*z.a.w) (l*(z.b.v+b^2*z.b.w))
def MarkC (b l : ℝ) (z : CR) (f : ℝ → ℂ) :=
  f b = point b l z ∧ HasDerivAt f (speedZ b l z) b

namespace Mark
variable {b : ℝ} {x y : DR} {f g : ℝ → ℝ}

theorem const (b t : ℝ) : Mark b (D.fix t) (fun _ => t) :=
  ⟨rfl,by simpa [D.fix] using hasDerivAt_const b t⟩

theorem sub (hx : Mark b x f) (hy : Mark b y g) : Mark b (x-y) (fun t => f t - g t) := by
  refine ⟨congrArg₂ (·-·) hx.1 hy.1,?_⟩
  change HasDerivAt _ (b*(x.w-y.w)) b
  rw [mul_sub];exact hx.2.sub hy.2

theorem add (hx : Mark b x f) (hy : Mark b y g) : Mark b (x+y) (fun t => f t + g t) := by
  refine ⟨congrArg₂ (·+·) hx.1 hy.1,?_⟩
  change HasDerivAt _ (b*(x.w+y.w)) b
  rw [mul_add];exact hx.2.add hy.2

theorem neg (hx : Mark b x f) : Mark b (-x) (fun t => -f t) := by
  refine ⟨congrArg Neg.neg hx.1,?_⟩
  change HasDerivAt _ (b*(-x.w)) b
  rw [mul_neg];exact hx.2.neg

theorem mul (hx : Mark b x f) (hy : Mark b y g) : Mark b (x*y) (fun t => f t * g t) := by
  refine ⟨congrArg₂ (·*·) hx.1 hy.1,?_⟩
  have hd := hx.2.mul hy.2
  rw [hx.1,hy.1] at hd
  change HasDerivAt _ (b*(x.w*y.v+x.v*y.w)) b
  rw [mul_add,←mul_assoc,mul_left_comm b x.v]
  exact hd

theorem div (hx : Mark b x f) (hy : Mark b y g) (hn : y.v ≠ 0) :
    Mark b (x/y) (fun t => f t / g t) := by
  refine ⟨congrArg₂ (·/·) hx.1 hy.1,?_⟩
  have hd := Divided.ratio_rate hx.2 hy.2 (hy.1.trans_ne hn)
  rw [hx.1,hy.1] at hd
  change HasDerivAt _ (b*((x.w-x.v/y.v*y.w)/y.v)) b
  rw [←mul_div_assoc,mul_sub,mul_left_comm b (x.v/y.v)]
  exact hd

theorem blend (l : ℝ) (hx : Mark b x f) (hy : Mark b y g) :
    MarkC b l ⟨x,y⟩ (fun t => posZ (f t) (t*l*g t)) := by
  refine ⟨by simp only [point,hx.1,hy.1],?_⟩
  have hd := ((hasDerivAt_id' b).mul_const l).mul hy.2
  rw [hy.1,one_mul,show l*y.v+b*l*(b*y.w)=l*(y.v+b^2*y.w) by ring] at hd
  exact hx.2.ofReal_comp.add (hd.ofReal_comp.mul_const I)
end Mark
end
end Lag.Cert
