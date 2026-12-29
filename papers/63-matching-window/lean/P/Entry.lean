module
public import P.Startup

@[expose] public section
noncomputable section
namespace Expo.Poisson.Startup
open Real Data Function Finset Equiv
open scoped Classical
variable {V : Front} {G : Regime} {δ : ℝ} {n m j : ℕ}

theorem trend (a : Startup V G δ) {x y : ℝ}
    (l : V.R ≤ x) (f : x ≤ y) (u : y ≤ G.D.N) (q : (j:ℝ) ≤ V.U)
    (b : G.D.N*exp (-(G.D.l*x)) ≤ V.U)
    (c : G.D.N*exp (-(G.D.l*x))-2*δ*V.U ≤ j+2) :
    G.trend y ((V.S:ℝ)+j+1) ≤ exp (-(δ*G.b)) := by
  have xp := a.lowR.trans_le l
  have yp := xp.trans_le f
  have p := a.r.ready.Np
  have e : G.a*y^2/G.D.N ≤ G.a*G.D.N := by
    rw [div_le_iff₀ p,mul_assoc G.a G.D.N,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp.le u 2) a.r.ap.le
  have t := mul_le_mul e (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left f
    a.r.ready.lp.le))) (exp_pos _).le (mul_nonneg a.r.ap.le p.le)
  rw [a.alpha] at t
  let s := (V.S:ℝ)+j+1
  have ds := a.pos
  have sp : 0 < (V.S:ℝ) := by exact_mod_cast a.early
  have ss : (V.S:ℝ) ≤ s := by unfold s;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hs := sp.trans_le ss
  have h : signal G.D G.a G.b y ≤ (1-2*δ)*s := by
    unfold signal s
    rw [a.alpha]
    linarith only [t,b,c,mul_le_mul_of_nonneg_left b ds.le,a.height,a.cushion,
      mul_le_mul_of_nonneg_left q ds.le,mul_le_mul_of_nonneg_left a.depth ds.le,
      a.small,sq_nonneg (1000*G.b),show 0 ≤ floorB G.b from sq_nonneg _]
  have k := (log_tangent (signal_pos a.r.ready a.r.ap a.r.bp y) hs).trans
    (show (signal G.D G.a G.b y-s)/s ≤ -2*δ by rw [div_le_iff₀ hs];linarith only [h])
  have v : 100/√s ≤ δ := le_trans (by gcongr) a.root
  rw [Regime.trend,potential,heightB,exp_le_exp]
  change G.b*(_-log s+100/√s) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (show log (signal G.D G.a G.b y)-log s+
    100/√s ≤ -δ by linarith only [k,v]) (zero_le_one.trans a.r.bp)]

theorem risk_cap (a : Startup V G δ) (w : Fin n → ℝ) (l : V.R ≤ size (Fin n))
    (f : size (Fin n) ≤ G.D.N) :
    risk G.D G.B w ≤ G.B*(G.D.N/V.R-1)^2 := by
  have p := a.lowR
  have q := p.trans_le l
  have b := a.r.ready.Np
  have v : ratioJ G.D w ≤ G.D.N/V.R := by
    unfold ratioJ
    rw [div_le_div_iff₀ (by positivity) p,mul_assoc,sq]
    gcongr
    exact singles_max _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (sub_nonneg.mpr ((one_le_div p).mpr (l.trans f))) (by linarith only [v])) 2)
    (zero_le_one.trans a.r.scale)

