module
public import L.PeakEngine
public import L.WideParity
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Wide Divided

def Suits (s : ℕ → ℝ) (r : Stack) (z : Tri) :=
  Dual s r.1 z.1 ∧ Dual s r.2.1 z.2.1 ∧ Dual s r.2.2 z.2.2

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem joint_under {a b : Box} {x y : ℝ} {n : ℕ}
    (ha : Rep s a x) (hb : Rep s b y) (h : underSum a b n = true) : |x|+|y| ≤ n := by
  simp only [underSum,Bool.and_eq_true_iff,decide_eq_true_iff] at h
  have hu := add_le_add (ha.size_le hs h.1.1) (hb.size_le hs h.1.2)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←mul_add,←Nat.cast_add] at hu
  have hv := hu.trans (Nat.cast_le.mpr h.2)
  rw [Nat.cast_mul] at hv
  exact le_of_mul_le_mul_left hv (Nat.cast_pos.mpr scale_pos)

variable {Z : CB} {W X : DB} {z : CR} {w x : DR}
  (hz : Pair s Z z) (hw : Dual s W w) (hx : Dual s X x)
include hz hw

theorem test_small (hc : sizeTest Z W = true) (hv : |x.v| ≤ 14) (hd : |x.w| ≤ 4) :
    SmallTri z.a z.b w x := by
  simp only [sizeTest,Bool.and_eq_true_iff] at hc
  have hh := hw.mul hs hz.2
  exact ⟨hv,by simpa only [Nat.cast_ofNat,D.mul_v] using joint_under hs hz.1.1 hh.1 hc.1.1.1,
    by simpa using joint_under hs hz.1.1 hz.2.1 hc.1.1.2,hd,
    by simpa only [Nat.cast_ofNat] using joint_under hs hz.1.2 hh.2 hc.1.2,
    by simpa using joint_under hs hz.1.2 hz.2.2 hc.2⟩

include hx
theorem spin_spec (o : Bool) (i : ℕ) {T : Stack} {t : Tri} (ht : Suits s T t) :
    Suits s (spin Z W X o i T) (recurTri z.a z.b w x o i t) := by
  obtain ⟨ha,hb,hc⟩ := ht
  have hd := offset_rep hs i
  have h₁ := (Dual.fix hs (signal_rep hs o i)).sub ((hx.mul hs ha).scaleBy hs hd)
  have h₂ := ((ha.add (hz.1.mul hs hb)).sub ((hw.mul hs hz.2).mul hs hc)).scaleBy hs hd
  have h₃ := ((hz.2.mul hs hb).add (hz.1.mul hs hc)).scaleBy hs hd
  exact ⟨h₁,h₂,h₃⟩

theorem roll_spec (o : Bool) (h : SmallTri z.a z.b w x) (i n : ℕ) (he : i+n=12) :
    Suits s (roll Z W X o i n) (abc z.a z.b w x o i) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    obtain ⟨⟨ha,hb⟩,hc⟩ := dd_tail hs h o
    exact ⟨ha,hb,hc⟩
  | succ n ih =>
    rw [tri_eq,roll]
    exact spin_spec hs hz hw hx o i (ih (i+1) (by omega))

theorem rolled_spec (o : Bool) (h : SmallTri z.a z.b w x) :
    Pair s (rolled Z W X o) (tails z w x o) :=
  (roll_spec hs hz hw hx o h 0 12 rfl).2
end Lag.Pack
