module
public import L.QuadStep
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Lift

def GoodTable (s : ℕ → ℝ) (T : Table) (Y : QD) :=
  Dual s T.1.1 Y.1.1 ∧ Dual s T.1.2 Y.1.2 ∧ Dual s T.2.1 Y.2.1 ∧ Dual s T.2.2 Y.2.2

variable {s : ℕ → ℝ} (hs : Model keep s)
  {u x c w j r : DR} {a b e f g k : DB}
  (hu : Dual s a u) (hx : Dual s b x) (hc : Dual s e c)
  (hw : Dual s f w) (hj : Dual s g j) (hr : Dual s k r)
include hs

theorem rep_unit (i : ℕ) : Rep s (frac 1 (i+1)) (unit i) := by
  simpa [unit,one_div] using rep_frac hs 1 (i+1) (by omega)

theorem table_tail (h : quadBound u x c w j r) :
    GoodTable s ((lump 16,lump 16),lump 16,lump 16) (polyQ u x c w j r 36) := by
  obtain ⟨ha,hb⟩ := h.prove.end_bound
  rw [quad_norm] at ha hb
  have hh {a b : ℝ} (ha : |a| ≤ 4*4) (hb : |b| ≤ 4*4) :
      Dual s (lump 16) ⟨a,b⟩ := rep_lump hs (by norm_num at *;assumption) (by norm_num at *;assumption)
  exact ⟨hh ha.1.1 hb.1.1,hh ha.1.2 hb.1.2,hh ha.2.1 hb.2.1,hh ha.2.2 hb.2.2⟩

include hu hx hc hw hj hr
theorem table_step (i : ℕ) {T : Table} {Y : QD} (h : GoodTable s T Y) :
    GoodTable s (adjust a b e f g k i T) (nextQ u x c w j r i Y) := by
  obtain ⟨A,B,P,Q⟩ := h
  have d := rep_unit hs i
  have m := hu.mul hs hc
  unfold adjust nextQ
  dsimp only
  split
  · exact ⟨(Dual.fix hs (one_rep hs)).add ((((hu.mul hs A).sub (hx.mul hs B)).sub hr).scaleBy hs d),
      (A.add B).scaleBy hs d,(((m.mul hs P).sub (hw.mul hs Q)).add B).scaleBy hs d,
      (P.add (hc.mul hs Q)).scaleBy hs d⟩
  exact ⟨((A.sub (hx.mul hs B)).scaleBy hs d).sub hj,
    (A.add (hu.mul hs B)).scaleBy hs d,(((hc.mul hs P).sub (hw.mul hs Q)).add B).scaleBy hs d,
    (P.add (m.mul hs Q)).scaleBy hs d⟩

theorem process_bounds (h : quadBound u x c w j r) (i n : ℕ) (he : i+n=36) :
    GoodTable s (process a b e f g k i n) (polyQ u x c w j r i) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    exact table_tail hs h
  | succ n ih =>
    rw [process,poly_step]
    exact table_step hs hu hx hc hw hj hr i (ih (i+1) (by omega))
end Lag.Pack
