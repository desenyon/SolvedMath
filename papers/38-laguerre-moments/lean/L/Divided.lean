module
public import L.Readout
@[expose] public section
noncomputable section
namespace Lag.Divided
open Complex Layers

abbrev Trio := ℝ × ℝ × ℝ

def shift (u v g x : ℝ) (y : Trio) : Trio :=
  (-x*y.1, y.1+u*y.2.1-g*v*y.2.2,v*y.2.1+u*y.2.2)

def sh (u v g x : ℝ) : Trio →L[ℝ] Trio where
  toFun := shift u v g x
  map_add' := by intro y z;ext <;> simp [shift] <;> ring
  map_smul' := by intro r y;ext <;> simp [shift] <;> ring
  cont := by unfold shift;fun_prop

def make (u v g x c h : ℝ) : Data Trio :=
  fun b => if b then ((c,0,0),(h,0,0),sh u v g x) else (0,0,ContinuousLinearMap.id ℝ Trio)

def solve (u v g x c h : ℝ) := solution 0 (make u v g x c h)
def read (w : ℝ) (d : ℂ) (y : Trio) : ℂ := y.1+d*(y.2.1+I*w*y.2.2)

def obs (w : ℝ) (d : ℂ) : Trio →L[ℝ] ℂ where
  toFun := read w d
  map_add' := by intro y z;simp [read];ring
  map_smul' := by intro r y;simp [read,real_smul];ring
  cont := by unfold read;fun_prop

def proj (z : ℂ) (w : ℝ) (d : ℂ) (b : Bool) : Trio →L[ℝ] ℂ :=
  if b then obs w d else z • obs w d

theorem leads (u v w x c h : ℝ) {z d : ℂ} (he : d=z^2+x)
    (hd : d=0 ∨ z^2 = u+I*w*v) :
    Read (make u v (w^2) x c h) (proj z w d) z c h 0 := by
  constructor
  · intro n
    let a := make u v (w^2) x c h
    change read w d ((a (parity (2*n))).1 + unit (2*n) • (a (parity (2*n))).2.1) = _
    simp [parity_even,make,a,read]
  · intro n
    let a := make u v (w^2) x c h
    change z * read w d ((a (parity (2*n+1))).1 + unit (2*n+1) • (a (parity (2*n+1))).2.1) = _
    simp [parity_odd,make,a,read]
  intro i y
  change proj z w d (parity i) ((make u v (w^2) x c h (parity i)).2.2 y) =
    z*proj z w d (parity (i+1)) y
  rw [parity_next]
  cases parity i
  · rfl
  change read w d (shift u v (w^2) x y) = z*(z*read w d y)
  have e : d*z^2=d*(u+I*w*v) := by rcases hd with h|h <;> simp [h]
  unfold read shift
  push_cast
  linear_combination (y.1:ℂ)*he - ((y.2.1:ℂ)+I*w*y.2.2)*e - d*w^2*v*y.2.2*I_sq

theorem as_formula (u v w x c h : ℝ) {z d : ℂ} (he : d=z^2+x)
    (hd : d=0 ∨ z^2 = u+I*w*v) :
    read w d (solve u v (w^2) x c h) = c*cosh z + h*kernelZ z := by
  exact (leads u v w x c h he hd).result.trans (by rw [zero_mul,add_zero])
end Lag.Divided
