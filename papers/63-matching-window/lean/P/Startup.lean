module
public import P.Cross

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {V : Front} {G : Regime} {δ : ℝ}

def amplification (U : ℝ) := exp 3*(U+1)
def overhead (V : Front) (G : Regime) (δ : ℝ) :=
  exp (-(δ*G.b)) +
  ((8*provisions G.b G.B+2*exp (2-G.D.g))/G.D.C+1/G.D.N) + G.η +
  (G.D.l*V.U+V.U/(G.D.N^2*G.D.l)+4*10^16/G.D.R) + G.B*(G.D.N/V.R-1)^2

structure Startup (V : Front) (G : Regime) (δ : ℝ) : Prop where
  ok : V.Ok
  r : G.Ok
  law : G.p = V.p
  cap : G.D.N = V.N + V.U
  same : V.D.N = G.D.N
  pos : 0 < δ
  small : δ ≤ 1/1000
  alpha : G.a = 1+8*δ
  pp : amplification V.U ≤ V.P
  tiny : 3*V.U^2 ≤ G.D.N
  thick : G.D.C ≤ G.D.l*V.R
  near : (1-δ)*G.D.N ≤ 2*V.R-V.N
  loss : 1/G.D.C ≤ δ
  cushion : 100*δ*V.U ≤ V.S
  depth : (V.S:ℝ) ≤ V.U
  height : floorB G.b+2 ≤ δ*V.U
  root : 100/√(V.S:ℝ) ≤ δ
  paid : amplification V.U*overhead V G δ ≤ V.base

namespace Startup
variable {F : Type} [Field F] [Fintype F] {n m : ℕ}
  {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem rate_eq (a : Startup V G δ) : V.D.l = G.D.l := by
  rw [a.ok.decay,a.r.decay,a.law]

theorem early (a : Startup V G δ) : 0 < V.S := by
  have u : 0 ≤ floorB G.b := sq_nonneg _
  exact_mod_cast (show 0 < (V.S:ℝ) by linarith only [a.cushion,a.height,u])

theorem lowR (a : Startup V G δ) : 0 < V.R :=
  (half_pos a.ok.ready.Np).trans_le a.ok.half

theorem sealed_bound (a : Startup V G δ) (y : V.R < size (Fin n)) (e : m+V.S=n) :
    (1-V.p)^m ≤ V.U/G.D.N ∧ G.D.N*exp (-(G.D.l*size (Fin n))) ≤ V.U := by
  have q : V.R-V.S ≤ (m:ℝ) := by
    simp only [size,Fintype.card_fin,← e,Nat.cast_add] at y
    linarith
  have t := a.ok.error q
  rw [a.same] at t
  have u := a.ok.noise_le (show V.R-V.S ≤ size (Fin n) by
    linarith [Nat.cast_nonneg (α:=ℝ) V.S])
  rw [a.same,noise,a.rate_eq] at u
  refine ⟨t,?_⟩
  rw [mul_comm,← le_div_iff₀ a.r.ready.Np]
  exact (exp_le_exp.mpr (by linarith : -(G.D.l*size (Fin n)) ≤ 1-G.D.l*size (Fin n))).trans u

theorem initial_mean (a : Startup V G δ) (h : ∀ i, Good V.p (w i) (d i))
    (v : total w ≤ V.N) (y : V.R < size (Fin n)) (e : m+V.S=n) :
    G.D.N*exp (-(G.D.l*size (Fin n)))-2*δ*V.U ≤ singles w*(1-V.p)^m ∧
      singles w*(1-V.p)^m ≤ V.U := by
  let x := size (Fin n)
  let q := exp (-(G.D.l*x))
  obtain ⟨b,t⟩ := a.sealed_bound y e
  have p := a.r.ready.Np
  have u := a.ok.high
  have l := a.ok.low
  have f : x ≤ G.D.N := (size_le h).trans (v.trans (a.same ▸ a.ok.start))
  have g : 0 ≤ (1-V.p)^m := pow_nonneg (by linarith) _
  have c : (m:ℝ) ≤ x := by simp [x,size,← e]
  have r : G.D.l = rate V.p := a.rate_eq ▸ a.ok.decay
  have j := gap_cost a.r.ready l u r (Nat.cast_nonneg m) (c.trans f)
  have d1 : 0 < 1-V.p := by linarith
  have i : (1-δ)*q ≤ (1-V.p)^m := by
    rw [← exp_log d1,← exp_nat_mul]
    apply (mul_le_mul_of_nonneg_right (show 1-δ ≤ exp (-δ) by linarith [add_one_le_exp (-δ)])
      (show 0 ≤ q from (exp_pos _).le)).trans
    unfold q
    rw [← exp_add,exp_le_exp]
    rw [gap] at j
    linarith only [a.loss,j,mul_le_mul_of_nonneg_left c a.r.ready.lp.le]
  have i2 : (1-δ)*G.D.N ≤ singles w := by
    linarith only [a.near,v,singles_min h,y]
  have z := mul_le_mul i2 i (mul_nonneg (by linarith [a.small]) (show 0 ≤ q from (exp_pos _).le))
    (singles_pos w)
  have pos : 0 ≤ G.D.N*q := mul_nonneg p.le (exp_pos _).le
  constructor
  · change G.D.N*q-_ ≤ _
    change G.D.N*q ≤ V.U at t
    linarith only [z,mul_le_mul_of_nonneg_left t a.pos.le,mul_nonneg (sq_nonneg δ) pos]
  apply (mul_le_mul ((singles_max w).trans f) b g p.le).trans
  rw [mul_div_cancel₀ _ p.ne']
