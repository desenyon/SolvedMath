module
public import L.Readout
@[expose] public section
noncomputable section
namespace Lag.Lift
open Complex Layers

abbrev Quad := (ℝ × ℝ) × ℝ × ℝ

def block (b : Bool) (u x c w : ℝ) (y : Quad) : Quad :=
  if b then
    ((u*y.1.1-x*y.1.2, y.1.1+y.1.2),
      u*c*y.2.1-w*y.2.2+y.1.2,y.2.1+c*y.2.2)
  else
    ((y.1.1-x*y.1.2,y.1.1+u*y.1.2),
      c*y.2.1-w*y.2.2+y.1.2,y.2.1+u*c*y.2.2)

def op (b : Bool) (u x c w : ℝ) : Quad →L[ℝ] Quad where
  toFun := block b u x c w
  map_add' := by intro y z;cases b <;> ext <;> simp [block] <;> ring
  map_smul' := by intro r y;cases b <;> ext <;> simp [block] <;> ring
  cont := by unfold block;cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

def seed (u x c w j r : ℝ) : Data Quad :=
  fun b => (((if b then 1 else -j,0),0,0),((if b then -r else 0,0),0,0),op b u x c w)

def run (u x c w j r : ℝ) := solution 0 (seed u x c w j r)

def view (a t : ℝ) (δ d : ℂ) (b : Bool) (y : Quad) : ℂ :=
  if b then y.1.1 + δ*a*y.1.2 + d*(y.2.1 + I*t*a*y.2.2)
  else (a:ℂ)*y.1.1 + δ*y.1.2 + d*((a:ℂ)*y.2.1+I*t*y.2.2)

def lens (a t : ℝ) (δ d : ℂ) (b : Bool) : Quad →L[ℝ] ℂ where
  toFun := view a t δ d b
  map_add' := by intro y z;cases b <;> simp [view] <;> ring
  map_smul' := by intro r y;cases b <;> simp [view,Complex.real_smul] <;> ring
  cont := by unfold view;cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem interpret (a x c t j r : ℝ) {δ d : ℂ} (he : d=δ^2+x)
    (hd : d=0 ∨ δ = (a:ℂ)*(c-1)+I*t) :
    Read (seed (a^2) x c (t^2) j r) (lens a t δ d) (a+δ) 1 (-r) (-(a:ℂ)*j) := by
  constructor
  · intro n
    change view a t δ d true ((seed (a^2) x c (t^2) j r (parity (2*n))).1 +
      unit (2*n) • (seed (a^2) x c (t^2) j r (parity (2*n))).2.1) = _
    simp [parity_even,view,seed]
  · intro n
    change view a t δ d false ((seed (a^2) x c (t^2) j r (parity (2*n+1))).1 +
      unit (2*n+1) • (seed (a^2) x c (t^2) j r (parity (2*n+1))).2.1) = _
    simp [parity_odd,view,seed]
  intro i y
  change view a t δ d (parity i) (block (parity i) (a^2) x c (t^2) y) =
    (a+δ)*view a t δ d (parity (i+1)) y
  rw [parity_next]
  have h : d*δ = d*((a:ℂ)*(c-1)+I*t) := by rcases hd with h|h <;> simp [h]
  cases parity i <;> simp [view,block]
  · linear_combination (y.1.2:ℂ)*a*he - ((y.2.1:ℂ)+I*t*a*y.2.2)*h -
      d*t^2*a*y.2.2*I_sq
  linear_combination (y.1.2:ℂ)*he - ((a:ℂ)*y.2.1+I*t*y.2.2)*h -
    d*t^2*y.2.2*I_sq
end Lag.Lift
