module
public import P.Terminal

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical

def stageFee (S : Stage) :=
  S.γ*exp (-(S.D.C-41)/100)*(cutoff S.D)^4*S.W

structure Boundary (G : Regime) (S : Stage) (E : Data) (δ : ℝ) : Prop where
  ok : G.Ok
  last : Stage.Terminal S E
  eq : S.D = G.D
  law : S.p = G.p
  power : S.b = G.b
  pos : 0 < δ
  single : 1 ≤ G.B*δ^2
  entry : G.D.R*volume G.D ≤ S.W
  gap : (1+δ)*volume G.D+1/S.γ+volume G.D/G.D.C+2 ≤
    S.a*volume G.D*exp (-S.ε)
  scale : S.a*G.D.C^2 ≤ G.a*(G.D.C-3*G.D.l)^2
  step : S.ε ≤ G.D.C-3*G.D.l
  budget : S.η+(S.D.C/S.D.l)*S.stepCost+stageFee S ≤ G.η

namespace Boundary
variable {G : Regime} {S : Stage} {E : Data} {δ s x : ℝ}
  {n : ℕ} {w : Fin n → ℝ}

theorem size_upper (r : Ready G.D) (hi : G.D.l*x ≤ G.D.C) :
    x ≤ G.D.C/G.D.l := (le_div_iff₀ r.lp).mpr (by linarith)

theorem few (r : Boundary G S E δ) (np : 0 < size (Fin n))
    (hi : G.D.l*size (Fin n) ≤ G.D.C) (t : G.D.thinFee w ≤ 1) :
    mom w 4 ≤ S.W := by
  have a := r.ok.ready
  have p := a.lp
  have q := a.Np
  have y := a.Rp
  apply le_trans _ r.entry
  have u := pow_le_pow_left₀ np.le (size_upper a hi) 2
  rw [thinFee,Data.scale,thin] at t
  rw [volume]
  field_simp at t ⊢
  have b : 0 ≤ mom w 4 := mom_nn w 2
  have j : G.D.N*mom w 4 ≤ G.D.R*size (Fin n)^2 := by
    apply le_of_mul_le_mul_right _ np
    linarith only [t,mul_nonneg (mul_pos q np).le b,mul_nonneg q.le (sq_nonneg (mom w 2))]
  field_simp at u
  linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg G.D.l),mul_le_mul_of_nonneg_left u y.le]

theorem single_cap (r : Boundary G S E δ) (np : 0 < size (Fin n))
    (hi : G.D.l*size (Fin n) ≤ G.D.C) (t : risk G.D G.B w ≤ 1) :
    singles w ≤ (1+δ)*volume G.D := by
  have a := r.ok.ready
  have p := a.lp
  have q := a.Np
  have u : surplus (ratioJ G.D w) ≤ δ := by
    apply le_of_sq_le_sq _ r.pos.le
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le r.ok.scale)
    exact t.trans r.single
  have d : ratioJ G.D w ≤ 1+δ := by
    linarith only [(show ratioJ G.D w-1 ≤ surplus (ratioJ G.D w) from le_max_right _ _).trans u]
  rw [ratioJ,div_le_iff₀ (sq_pos_of_pos np)] at d
  have y := pow_le_pow_left₀ np.le (size_upper a hi) 2
  rw [volume,← mul_div_assoc,le_div_iff₀ q]
  rw [mul_comm]
  exact d.trans (mul_le_mul_of_nonneg_left y (by linarith [r.pos]))
