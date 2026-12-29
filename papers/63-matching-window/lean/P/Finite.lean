module
public import P.EntryCost

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {V : Front} {G : Regime} {δ : ℝ} {n m j : ℕ}

def bill (V : Front) :=
  V.κ*V.D.wall V.N 1 + V.P*(V.N/(V.D.N^2*V.D.l)) + V.base +
    max 0 (V.N-V.R+V.S)*(annual V.U V.P/V.D.N)

theorem Startup.finite {F : Type} [Field F] [Fintype F] {S : Stage} {E : Data}
    (a : Startup V G δ) (b : Boundary G S E δ) (odd : (2:F) ≠ 0)
    (g : Arc F V.D.c) (g' : Arc F G.D.c) (g'' : Arc F E.c)
    (i : V.N = n) (f : V.R ≤ V.N) (z : F) (l : 0 ≤ V.p) (u : V.p ≤ 1) :
    |bias (fun _ : Fin n => seed F l u) z| ≤ bill V := by
  have v : V.Exit F := a.exit (Regime.middle b.ok odd g' (b.exit odd g''))
  let w := fun _ : Fin n => (1:ℝ)
  have m : total w = V.N := by simp [i,w,total]
  have s : sqWt w = V.N := by simp [i,w,sqWt]
  have y : size (Fin n) = V.N := by simp [size,i]
  have h := Front.initial a.ok odd g v n (n:=n) (k:=0) (w:=w)
    (d:=fun _ => seed F l u) (fun _ => good_seed F l u a.ok.high)
    m.le (by linarith) rfl (Nat.zero_le _)
  have jp : 0 ≤ V.bound w n 0 := price_nn a.ok.ready m.le
    (zero_le_one.trans a.ok.pp) a.ok.pos (a.ok.clk _)
  have e : V.bound w n 0 = bill V := by
    unfold Front.bound quoteAt Front.clock bank squareFee bill
    rw [m,s,y,← i,Nat.cast_zero]
    rw [_root_.zero_add]
    ring
  rw [← e]
  exact (scored _ h z).trans (mul_le_of_le_one_right jp (pr_le _ _))

