module
public import L.TriSize
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Divided

variable {s : ℕ → ℝ} (hs : Model keep s) {b d : DB} {u x : DR}
include hs

theorem signal_rep (o : Bool) (i : ℕ) :
    Rep s (if o then frac 1 (2*i+1) else num 1) (signal o i) := by
  cases o
  · simpa only [Nat.cast_one] using! rep_num hs 1
  simpa [unit,one_div,signal] using rep_frac hs 1 (2*i+1) (by omega)

theorem offset_rep (i : ℕ) : Rep s (frac 1 ((2*i+1)*(2*i+2))) (offset i) := by
  have he := rep_frac hs 1 ((2*i+1)*(2*i+2)) (by positivity)
  rw [Nat.cast_one,Nat.cast_mul,one_div,mul_inv] at he
  simpa [offset,unit,show (2:ℝ) = 1+1 by norm_num,add_assoc] using he

def Matches (s : ℕ → ℝ) (S : DB × DB) (z : Tri) := Dual s S.1 z.1 ∧ Dual s S.2 z.2.1

theorem half_step (hu : Dual s b u) (hx : Dual s d x) (o : Bool) (i : ℕ)
    {S : DB × DB} {z : Tri} (hz : Matches s S z) :
    Matches s (halfDD b d o i S) (recurTri u 0 0 x o i z) := by
  have hh : z.1+u*z.2.1-(0:DR)*0*z.2.2 = z.1+u*z.2.1 := by
    apply D.ext <;> simp
  unfold recurTri
  dsimp only
  rw [hh]
  have a := ((hx.mul hs hz.1).scaleBy hs (offset_rep hs i))
  have e := Dual.sub (Dual.fix hs (signal_rep hs o i)) a
  have g := (hz.1.add (hu.mul hs hz.2)).scaleBy hs (offset_rep hs i)
  exact ⟨e,g⟩

theorem dd_tail {u v g x : DR} (h : SmallTri u v g x) (o : Bool) :
    Matches s (lump 4,lump 4) (abc u v g x o 12) ∧
    Dual s (lump 4) (abc u v g x o 12).2.2 := by
  obtain ⟨ha,hb⟩ := (h.prove o).end_bound
  rw [trio_norm,mul_one] at ha hb
  have h₀ {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) : Dual s (lump 4) ⟨a,b⟩ :=
    rep_lump hs (by simpa) (by simpa)
  exact ⟨⟨h₀ ha.1 hb.1,h₀ ha.2.1 hb.2.1⟩,h₀ ha.2.2 hb.2.2⟩

theorem dd_spec (hu : Dual s b u) (hx : Dual s d x) (o : Bool) (h : SmallTri u 0 0 x)
    (i n : ℕ) (he : i+n=12) : Matches s (dd b d o i n) (abc u 0 0 x o i) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    exact (dd_tail hs h o).1
  | succ n ih =>
    rw [tri_eq,dd]
    exact half_step hs hu hx o i (ih (i+1) (by omega))
end Lag.Pack
