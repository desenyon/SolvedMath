module
public import L.Process
@[expose] public section
namespace Lag.Pack
open Cert Layers Lift Divided Ball

def under (a : Box) (n : ℕ) := a.ok && decide (a.size ≤ scale*n)

def short (a b c d : DB) :=
  under c.v 9 && under ((a*c).v+(a*c).v) 19 && under c.w 5 && under (a*c).w 5 &&
  under b.v 4 && under b.w 4 && under d.v 4 && under d.w 4

def inputs (u x t : Box) :=
  let r := mer u x
  let U : DB := ⟨u,num 2*u*r⟩
  let X : DB := ⟨x,num 2⟩
  let S := dd U X true 0 12
  let h := (dd U X false 0 12).2
  let j := (S.2/h).v
  let J : DB := ⟨j,-j*r⟩
  let k := times (fixed 1 16) J
  let d := times (num 1-t) X
  let c := D.fix (num 1) - k*d
  let y := S.1/h
  (U,J,c,y)

def screen (u x t : Box) :=
  let p := inputs u x t
  under p.1.w 4 && short p.1 p.2.1 p.2.2.1 p.2.2.2

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem rep_under {a : Box} {x : ℝ} {n : ℕ} (ha : Rep s a x) (h : under a n = true) :
    |x| ≤ (n:ℝ) := by
  rw [under,Bool.and_eq_true_iff,decide_eq_true_iff] at h
  have he := (ha.size_le hs h.1).trans (Nat.cast_le.mpr h.2)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr scale_pos)

theorem Dual.scaleRight {a : DB} {x : DR} {c : Box} {r : ℝ} (ha : Dual s a x)
    (hc : Rep s c r) : Dual s (times c a) (x*D.fix r) := by
  rw [show x*D.fix r=D.fix r*x by apply D.ext <;> simp [mul_comm]]
  exact ha.scaleBy hs hc

theorem kilo {a : DB} {x : DR} (ha : Dual s a x) :
    Dual s (times (fixed 1 16) a) (x*D.fix (1/16)) := by
  apply ha.scaleRight hs
  simpa using rep_fixed hs (m:=1) (n:=16) (by decide) (by decide)
theorem milli {a : DB} {x : DR} (ha : Dual s a x) :
    Dual s (times (fixed 1 8) a) (x*D.fix (1/8)) := by
  apply ha.scaleRight hs
  simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)

theorem Pair.times {a b : CB} {x y : CR} {c : DB} {r : DR}
    (hc : Dual s c r) (ha : Pair s a x) (hb : Pair s b y) :
    Pair s (Cx.times c a b) (Cx.times r x y) :=
  ⟨(ha.1.mul hs hb.1).sub ((hc.mul hs ha.2).mul hs hb.2),
    (ha.2.mul hs hb.1).add (ha.1.mul hs hb.2)⟩

omit hs in
theorem Pair.sub {a b : CB} {x y : CR} (ha : Pair s a x) (hb : Pair s b y) :
    Pair s (a-b) (x-y) :=
  ⟨ha.1.sub hb.1,ha.2.sub hb.2⟩

theorem Pair.act {a : CB} {x : CR} {c : DB} {r : DR} (hc : Dual s c r) (ha : Pair s a x) :
    Pair s (Cx.act c a) (Cx.act r x) := ⟨hc.mul hs ha.1,hc.mul hs ha.2⟩

theorem Pair.real {a : DB} {x : DR} (ha : Dual s a x) : Pair s (Cx.real a) (Cx.real x) :=
  ⟨ha,rep_zero hs,rep_zero hs⟩
end Lag.Pack
