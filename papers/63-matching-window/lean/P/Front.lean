module
public import P.Round

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical

structure Front where
  D : Data
  p : ℝ
  N : ℝ
  κ : ℝ
  P : ℝ
  U : ℝ
  S : ℕ
  R : ℝ
  base : ℝ

namespace Front
variable {G : Front} {F : Type} [Field F] [Fintype F] {n m k : ℕ}

structure Ok (G : Front) : Prop where
  ready : Ready G.D
  low : 0 ≤ G.p
  high : G.p ≤ 1/2
  decay : G.D.l = rate G.p
  start : G.N ≤ G.D.N
  thick : G.D.C ≤ G.D.l*G.R
  half : G.D.N/2 ≤ G.R
  cap : (G.S:ℝ) ≤ G.D.K
  pos : 0 ≤ G.κ
  pp : 1 ≤ G.P
  bp : 0 ≤ G.base
  up : 0 ≤ G.U
  uc : 2*G.U ≤ G.D.N
  budget : noise G.D (G.R-G.S) ≤ G.U/G.D.N
  stop : ∀ x s : ℝ, G.R-1 ≤ x → x ≤ G.R → 1 ≤ s → s ≤ G.S+1 →
    1 ≤ G.κ*G.D.wall x s

def clock (G : Front) (m : ℕ) :=
  G.base + max 0 ((m:ℝ)-G.R+G.S)*(annual G.U G.P/G.D.N)

def bound (G : Front) (w : Fin n → ℝ) (m k : ℕ) :=
  quoteAt G.D G.N G.κ G.P w (k+1) (G.clock m)

theorem Ok.clk (r : G.Ok) (m : ℕ) : 0 ≤ G.clock m :=
  add_nonneg r.bp (mul_nonneg (le_max_left _ _) (div_nonneg
    (annual_pos r.up (zero_le_one.trans r.pp)) r.ready.Np.le))

theorem tick (G : Front) (w : Fin n → ℝ) (m k : ℕ) (h : G.R-G.S ≤ (m:ℝ)) :
    G.bound w (m+1) k = G.bound w m k + annual G.U G.P/G.D.N := by
  unfold bound quoteAt clock
  rw [Nat.cast_add,Nat.cast_one,max_eq_right (by linarith : 0 ≤ (m:ℝ)+1-G.R+G.S),
    max_eq_right (by linarith : 0 ≤ (m:ℝ)-G.R+G.S)]
  ring

theorem Ok.noise_le (r : G.Ok) {x : ℝ} (h : G.R-G.S ≤ x) :
    noise G.D x ≤ G.U/G.D.N := by
  apply le_trans _ r.budget
  rw [noise,noise,exp_le_exp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h r.ready.lp.le) _

theorem Ok.error (r : G.Ok) (h : G.R-G.S ≤ (m:ℝ)) :
    (1-G.p)^m ≤ G.U/G.D.N := by
  apply le_trans _ (r.noise_le h)
  have q : 0 < 1-G.p := by linarith [r.high]
  rw [noise,← exp_log q,← exp_nat_mul,exp_le_exp]
  have b := (gap_bounds r.low r.high).1
  rw [gap] at b
  have u : log (1-G.p) ≤ -G.D.l := by rw [r.decay,rate]; linarith only [b,sq_nonneg G.p]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

def Exit (G : Front) (F : Type) [Field F] [Fintype F] :=
  ∀ {n m : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → total w ≤ G.N →
    G.R < size (Fin n) → m+G.S=n → Early d m G.S (G.bound w m G.S)

theorem Ok.floor (r : G.Ok) : (G.S:ℝ)+2 ≤ G.R := by
  have d := r.ready
  have u : 1 ≤ G.D.L^2 := by nlinarith [d.big,d.top]
  linarith only [r.cap,r.half,d.early,mul_le_mul_of_nonneg_right u
    (show 0 ≤ G.D.K by linarith [d.kp]),d.kp]
