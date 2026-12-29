module
public import P.Running

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
open scoped Classical

structure Regime where
  D : Data
  p : ℝ
  a : ℝ
  b : ℝ
  B : ℝ
  η : ℝ

namespace Regime
variable {G : Regime} {n s m : ℝ}

structure Ok (G : Regime) : Prop where
  ready : Ready G.D
  low : 0 ≤ G.p
  high : G.p ≤ 1/2
  decay : G.D.l = rate G.p
  ap : 0 < G.a
  bp : 1 ≤ G.b
  scale : 1 ≤ G.B
  small : G.b*G.D.l ≤ 1/100
  ep : 0 ≤ G.η

def trend (G : Regime) (n s : ℝ) := potential G.b (signal G.D G.a G.b n) s
def amount (G : Regime) (n m s : ℝ) :=
  G.trend n s + meter G.D G.b G.B n m + G.η

theorem Ok.nonneg (r : G.Ok) (mp : 0 ≤ m) (n s : ℝ) : 0 ≤ G.amount n m s :=
  add_nonneg (add_nonneg (potential_pos _ _ _).le
    (meter_nn r.ready r.bp r.scale mp n)) r.ep

theorem Ok.excess (r : G.Ok) (sp : 0 < s) (h : G.trend n s ≤ 1) :
    LargeS G.b s :=
  ⟨r.bp,(signal_floor r.ready r.ap G.b n).trans
    (under r.bp (signal_pos r.ready r.ap r.bp n) sp h)⟩

theorem Ok.transport (r : G.Ok) (z : Room G.D n) (mp : 0 ≤ m)
    (q : m+1 ≤ n) (sp : 1 ≤ s) (h : G.trend n s ≤ 1) :
    move G.D n s (G.amount (n-1) m s) (G.amount n m (s+1)) (G.amount (n-3) m (s-2)) +
      errors G.D G.B n ≤ G.amount n (m+1) s := by
  have l := z.floor r.ready
  have p := meter_mono r.ready r.bp r.scale mp (by linarith : 0 < n-1)
    (by linarith : n-1 ≤ n)
  have t := meter_mono r.ready r.bp r.scale mp (by linarith : 0 < n-3)
    (by linarith : n-3 ≤ n)
  have b := sub_nonneg.mpr (B_range r.ready z sp).2
  have o : 0 ≤ 16/n := div_nonneg (by norm_num) (z.np r.ready).le
  have j := signal_drift r.ready z r.ap r.bp (zero_lt_one.trans_le sp) r.small h
  unfold amount trend move
  unfold move at j
  linarith only [j,meter_step r.ready z r.bp r.scale mp q,
    mul_le_mul_of_nonneg_left p b,mul_le_mul_of_nonneg_left t o]

variable {F : Type} [Field F] [Fintype F] {k i j : ℕ}

def bound (G : Regime) (w : Fin i → ℝ) (j k : ℕ) :=
  line G.D G.B (G.amount (size (Fin i)) j (k+1)) w

def Within (G : Regime) (x : ℝ) := G.D.C - 3*G.D.l ≤ G.D.l*x

def Exit (G : Regime) (F : Type) [Field F] [Fintype F] :=
  ∀ {n m k : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → total w ≤ G.D.N →
    G.Within (size (Fin n)) → G.D.l*size (Fin n) < G.D.C →
    m+k=n → G.trend (size (Fin n)) (k+1) ≤ 1 →
    reserveJ G.D G.B w ≤ 1 → miss d m ≤ G.trend (size (Fin n)) (k+1) + G.η + reserveJ G.D G.B w

def Claim (G : Regime) (F : Type) [Field F] [Fintype F] (m : ℕ) :=
  ∀ {n k : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → total w ≤ G.D.N →
    G.Within (size (Fin n)) → m+k=n → miss d m ≤ G.bound w m k
