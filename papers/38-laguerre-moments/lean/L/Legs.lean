module
public import L.Downhill
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Set Filter Topology Divided Cert Pack Layers

theorem delta_scale (r u v g x : ℝ) :
    delta (r*u) (r*v) (r*g) (r*x) = r • delta u v g x := by
  funext k
  cases k <;> ext <;> simp [delta,velMap,vel]

def tails (z : CR) (w x : DR) (o : Bool) : CR :=
  let h := abc z.a z.b w x o 0
  ⟨h.2.1,h.2.2⟩

theorem tail_marks {b l : ℝ} {z : CR} {U V : ℝ → ℝ}
    (hu : Mark b z.a U) (hv : Mark b z.b V) (o : Bool) :
    MarkC b l (tails z (watt b l) (xb (b^2)) o)
      (fun y => entry (U y) (V y) (y*l) (y^2) (if o then 0 else 1) (if o then 1 else 0)) := by
  let c : ℝ := if o then 0 else 1
  let h : ℝ := if o then 1 else 0
  let x := xb (b^2)
  let w := watt b l
  let m := fun y => solve (U y) (V y) ((y*l)^2) (y^2) c h
  have hw : Mark b w (fun y => (y*l)^2) := by
    simp only [mul_pow]
    have he : w = xb (b^2)*D.fix (l^2) := by apply D.ext <;> simp [w,watt,xb]
    rw [he]
    exact (xb_mark b).mul (Mark.const b _)
  have hm := solve_rate (g:=fun y => (y*l)^2) c h hu.2 hv.2 (xb_mark b).2 (hw.mul hv).2
  have he : (b*l)^2 = w.v := hw.1
  rw [hu.1,hv.1,he] at hm
  unfold solveD at hm
  rw [delta_scale,Layers.rate,map_smul] at hm
  obtain ⟨h₁,h₂⟩ := split_rate (split_rate hm).2
  have h₃ : Mark b (tails z w x o).a (fun y => (m y).2.1) :=
    ⟨by simp only [m,hu.1,hv.1,he];rfl,h₁⟩
  have h₄ : Mark b (tails z w x o).b (fun y => (m y).2.2) :=
    ⟨by simp only [m,hu.1,hv.1,he];rfl,h₂⟩
  apply (h₃.blend l h₄).congr
  filter_upwards with y
  change posZ _ _ = rowZ _ (m y)
  unfold rowZ posZ
  push_cast
  ring

def tiltJet (p x t : ℝ) : CR :=
  ⟨-(D.fix (p*(1/16)))*xb x*D.fix (1-t),D.fix 1⟩
def frame (p x t : ℝ) : CR :=
  let K := D.fix (p*(1/16))
  ⟨D.fix 1+K*K*xb x*D.fix (1-t),-D.fix (p*(1/8))⟩

theorem tilt_mark (p b l : ℝ) :
    MarkC b l (tiltJet p (b^2) (l^2)) (fun y => stepZ p y l) := by
  have h := ((((Mark.const b (p*(1/16))).neg.mul (xb_mark b)).mul
    (Mark.const b (1-l^2))).blend l (Mark.const b 1))
  exact h.congr (Eventually.of_forall (fun _ => by simp [stepZ,biasZ]))

theorem frame_mark (p b l : ℝ) :
    MarkC b l (frame p (b^2) (l^2)) (fun y => multiplier p y l) := by
  have k := Mark.const b (p*(1/16))
  exact ((Mark.const b 1).add (((k.mul k).mul (xb_mark b)).mul
    (Mark.const b (1-l^2)))).blend l (Mark.const b (p*(1/8))).neg

def deltaJet (p x t : ℝ) := Cx.times (xb x*D.fix t) (tiltJet p x t) (tiltJet p x t)

theorem watt_eq (b l : ℝ) : xb (b^2)*D.fix (l^2) = watt b l := by
  apply D.ext <;> simp [watt,xb]

theorem leg_mark (p b l : ℝ) (o : Bool) :
    MarkC b l (tails (deltaJet p (b^2) (l^2)) (xb (b^2)*D.fix (l^2)) (xb (b^2)) o)
      (fun y => leg p y l (if o then 0 else 1) (if o then 1 else 0)) := by
  have h := ((Mark.const b (p*(1/16))).neg.mul (xb_mark b)).mul (Mark.const b (1-l^2))
  have hw := (xb_mark b).mul (Mark.const b (l^2))
  have h₁ := Mark.const b 1
  rw [watt_eq]
  exact tail_marks (z:=deltaJet p (b^2) (l^2)) (U:=fun y => legU p y l) (V:=fun y => legV p y l)
    ((h.mul h).sub ((hw.mul h₁).mul h₁)) ((h₁.mul h).add (h.mul h₁)) o
end Lag.Wide
