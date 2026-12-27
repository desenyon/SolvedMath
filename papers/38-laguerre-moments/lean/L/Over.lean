module
public import L.Legs
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex
theorem D.div_vx (z r : DR) : (z/r).v = z.v/r.v := rfl
theorem D.div_wx (z r : DR) : (z/r).w = (z.w-z.v/r.v*r.w)/r.v := rfl

theorem MarkC.over {b l : ℝ} {z : CR} {r : DR} {f : ℝ → ℂ} {u : ℝ → ℝ}
    (hz : MarkC b l z f) (hu : Mark b r u) (hn : r.v ≠ 0) :
    MarkC b l (Cx.over z r) (fun q => f q / (u q:ℂ)) := by
  have he := ofReal_ne_zero.mpr hn
  have mon : (u b:ℂ) ≠ 0 := by rwa [hu.1]
  have hd := hz.2.div hu.2.ofReal_comp mon
  rw [hz.1,hu.1] at hd
  constructor
  · simp only [hz.1,hu.1,point,posZ,Cx.over,D.div_vx]
    push_cast
    ring
  convert hd using 1
  simp only [speedZ,point,posZ,Cx.over,D.div_vx,D.div_wx]
  push_cast
  field_simp
  ring
end Lag.Cert
