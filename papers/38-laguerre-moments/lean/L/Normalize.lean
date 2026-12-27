module
public import L.InkJet
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex Set Filter Topology

theorem D.ext {z w : DR} (hv : z.v=w.v) (hw : z.w=w.w) : z=w := by
  cases z;cases w;congr
theorem Cx.ext {z w : CR} (ha : z.a=w.a) (hb : z.b=w.b) : z=w := by
  cases z;cases w;congr

def xb (x : ℝ) : DR := ⟨x,2⟩
def sb (a r : ℝ) : DR := ⟨a,a*r⟩
def raise (s : DR) (z : CR) : CR := ⟨z.a,s*z.b⟩
def axis (u x t : ℝ) (r : ℝ) : DR := ⟨x*t*u,2*t*u+x*t*(2*u*r)⟩
def span (x t : ℝ) := xb x * D.fix (1-t)

theorem rise_mul (a r b l : ℝ) (z w : CR) :
    Cx.times (watt b l) (raise (sb a r) z) (raise (sb a r) w) =
      raise (sb a r) (Cx.times (axis (a^2) (b^2) (l^2) r) z w) := by
  apply Cx.ext <;> apply D.ext <;> simp [Cx.times,watt,raise,axis,sb] <;> ring

theorem xb_mark (b : ℝ) : Mark b (xb (b^2)) (fun y => y^2) := by
  refine ⟨rfl,?_⟩
  simpa [xb,mul_comm] using! (hasDerivAt_id' b).pow 2

theorem span_mark (b l : ℝ) : Mark b (span (b^2) (l^2)) (fun y => y^2*(1-l^2)) :=
  (xb_mark b).mul (Mark.const b _)

def complement (x t : ℝ) (z : CR) :=
  Cx.real (D.fix 2) - Cx.act (span x t) z
def finish (u x t r : ℝ) (z : CR) :=
  Cx.times (axis u x t r) z (complement x t z)

theorem rise_complement (s : DR) (x t : ℝ) (z : CR) :
    complement x t (raise s z) = raise s (complement x t z) := by
  apply Cx.ext <;> apply D.ext <;> simp [complement,raise,Cx.act,Cx.real] <;> ring

variable {a r b l p : ℝ} {z : CR}
theorem complete_back (h : MarkC b l (raise (sb a r) z) (fabric p l)) :
    MarkC b l (raise (sb a r) (complement (b^2) (l^2) z)) (back fabric p l) := by
  rw [←rise_complement]
  have he := (MarkC.real l (Mark.const b 2)).sub (MarkC.act (span_mark b l) h)
  exact he.congr (Eventually.of_forall fun x => by simp only [back,ofReal_ofNat])

theorem complete_mark (h : MarkC b l (raise (sb a r) z) (fabric p l)) :
    MarkC b l (raise (sb a r) (finish (a^2) (b^2) (l^2) r z)) (productZ fabric p l) := by
  rw [finish,←rise_mul]
  exact h.mul (complete_back h)
end Lag.Cert
