module
public import L.Calc
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Divided

abbrev Tri := DR × DR × DR
def signal (o : Bool) (i : ℕ) := if o then unit (2*i) else 1
def offset (i : ℕ) := unit (2*i)*unit (2*i+1)

def frontD (u v g x : DR) (o : Bool) := make u.v v.v g.v x.v (if o then 0 else 1) (if o then 1 else 0)
def backD (u v g x : DR) := delta u.w v.w (g*v).w x.w

def mixTri (y z : Trio) : Tri := (⟨y.1,z.1⟩,⟨y.2.1,z.2.1⟩,⟨y.2.2,z.2.2⟩)

def abc (u v g x : DR) (o : Bool) (i : ℕ) : Tri :=
  let a := frontD u v g x o
  mixTri (solution (2*i) a) (rate (2*i) a (backD u v g x))

def recurTri (u v g x : DR) (o : Bool) (i : ℕ) (Y : Tri) : Tri :=
  let k := D.fix (offset i)
  (D.fix (signal o i) - k*(x*Y.1),
    k*(Y.1+u*Y.2.1-g*v*Y.2.2),k*(v*Y.2.1+u*Y.2.2))

theorem odd_even (u v g x : DR) (o : Bool) (i : ℕ) :
    let a := frontD u v g x o
    let b := backD u v g x
    solution (2*i+1) a = unit (2*i+1) • solution (2*(i+1)) a ∧
    rate (2*i+1) a b = unit (2*i+1) • rate (2*(i+1)) a b := by
  intro a b
  rw [solve_eq (2*i+1),rate_eq (2*i+1),show 2*i+1+1=2*(i+1) by omega]
  have e : a (parity (2*i+1))=(0,0,ContinuousLinearMap.id ℝ Trio) := by rw [parity_odd];rfl
  have f : b (parity (2*i+1))=0 := by rw [parity_odd];rfl
  have h {w : Data Trio} : coef (2*i+1) w =
      (w (parity (2*i+1))).1 + unit (2*i+1) • (w (parity (2*i+1))).2.1 := rfl
  have k {w : Data Trio} : move (2*i+1) w = (w (parity (2*i+1))).2.2 := rfl
  simp [h,k,e,f]

theorem tri_eq (u v g x : DR) (o : Bool) (i : ℕ) :
    abc u v g x o i = recurTri u v g x o i (abc u v g x o (i+1)) := by
  let a := frontD u v g x o
  let b := backD u v g x
  have e : coef (2*i) a = (signal o i,0,0) := by
    change (a (parity (2*i))).1 + unit (2*i) • (a (parity (2*i))).2.1 = _
    cases o <;> simp [parity_even,a,signal,frontD,make]
  have f : coef (2*i) b = 0 := by
    change (b (parity (2*i))).1 + unit (2*i) • (b (parity (2*i))).2.1 = _
    simp [parity_even,b,backD,delta]
  have h : move (2*i) a = sh u.v v.v g.v x.v := by
    change (a (parity (2*i))).2.2 = _
    rw [parity_even];rfl
  have k : move (2*i) b = velMap u.w v.w (g*v).w x.w := by
    change (b (parity (2*i))).2.2 = _
    rw [parity_even];rfl
  change mixTri (solution (2*i) a) (rate (2*i) a b) =
    recurTri u v g x o i (mixTri (solution (2*(i+1)) a) (rate (2*(i+1)) a b))
  obtain ⟨ha,hb⟩ := odd_even u v g x o i
  rw [solve_eq (2*i),rate_eq (2*i),e,f,h,k,ha,hb]
  generalize solution (2*(i+1)) a = Y
  generalize rate (2*(i+1)) a b = Z
  apply Prod.ext
  · apply D.ext <;> simp [recurTri,mixTri,sh,velMap,shift,vel,offset] <;> ring
  apply Prod.ext <;> apply D.ext <;> simp [recurTri,mixTri,sh,velMap,shift,vel,offset] <;> ring
end Lag.Pack
