module
public import P.Entry

@[expose] public section
noncomputable section
namespace Expo.Poisson.Startup
open Real Data Function Finset Equiv
open scoped Classical
variable {V : Front} {G : Regime} {δ : ℝ} {n m j : ℕ}

variable {F : Type} [Field F] [Fintype F] {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem padded (a : Startup V G δ) (r : ∀ m, G.Claim F m)
    (h : ∀ i, Good V.p (w i) (d i))
    (v : total w ≤ V.N) (y : V.R < size (Fin n)) (e : m+V.S=n)
    (u : V.p ≤ 1) (q : (j:ℝ) ≤ V.U) (c : singles w*(1-V.p)^m ≤ j+2) :
    miss (pad (seed F a.ok.low u) d j) m ≤
      overhead V G δ + (V.D.squareFee w+V.D.l*(V.N-total w)) := by
  have p := a.r.ready.Np
  have l := a.r.ready.lp
  have z := pad_good h a.ok.low u a.ok.high j
  have t : total (pad 1 w j) ≤ G.D.N := by rw [pad_total,a.cap];exact add_le_add v q
  have b := (size_le z).trans t
  have f : size (Fin n) ≤ size (Fin (n+j)) := by simp [size]
  have x := y.le.trans f
  have k := a.thick.trans (mul_le_mul_of_nonneg_left x l.le)
  have i := a.trend y.le f b q (a.sealed_bound y e).2
    ((a.initial_mean h v y e).1.trans c)
  have mp : (m:ℝ) ≤ G.D.N := le_trans (by simp [size,← e]; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) V.S]) b
  have g := meter_max a.r.ready a.r.bp a.r.scale (Nat.cast_nonneg m)
    (a.lowR.trans_le x) mp
  have thin := thin_entry a.r.ready _ (fun i => (z i).low)
    (le_trans (by rw [← a.same];exact a.ok.half) x)
  have risk' := a.risk_cap (pad 1 w j) x b
  have zz : ∀ i, Good G.p (pad 1 w j i) (pad (seed F a.ok.low u) d j i) := by rw [a.law];exact z
  apply (r m zz t (by unfold Regime.Within;linarith only [k,l])
    (show m+(V.S+j)=n+j by omega)).trans
  unfold Regime.bound line Regime.amount reserveJ stock massFee squareFee overhead
  rw [pad_total,pad_sq,Nat.cast_add,a.same,a.rate_eq,add_div]
  have mass : G.D.N-total w = V.N-total w+V.U := by rw [a.cap];ring
  linarith only [i,g,thin,risk',mul_nonneg l.le (Nat.cast_nonneg j : 0 ≤ (j:ℝ)),
    congrArg (fun y => G.D.l*y) mass,div_le_div_of_nonneg_right q (show 0 ≤ G.D.N^2*G.D.l by positivity)]

theorem exit (a : Startup V G δ) (r : ∀ m, G.Claim F m) : V.Exit F := by
  intro n m w d h v y e
  have p := a.r.ready.Np
  have g := a.ok.high
  have u : V.p ≤ 1 := by linarith
  have b := (a.sealed_bound y e).1
  have t : size (Fin n) ≤ G.D.N := (size_le h).trans (v.trans (a.same ▸ a.ok.start))
  have sm : V.U/G.D.N ≤ 1/2 := by rw [div_le_iff₀ p,← a.same];linarith only [a.ok.uc]
  have fee : 3*size (Fin n)*((1-V.p)^m)^2 ≤ 1 := by
    have : 0 ≤ 1-V.p := sub_nonneg.mpr u
    apply le_trans (b:=3*G.D.N*(V.U/G.D.N)^2) (by gcongr)
    field_simp
    linarith only [a.tiny]
  obtain ⟨j,dj,c,hj⟩ := pad_bound h a.ok.low u g (b.trans sm) fee
  have q := dj.trans (a.initial_mean h v y e).2
  apply early_pad a.early (hj.trans (mul_le_mul_of_nonneg_right _ (pr_nonneg _ _)))
  have ap : exp 3*(j+1) ≤ amplification V.U := mul_le_mul_of_nonneg_left
    (add_le_add_left q _) (exp_pos _).le
  apply (mul_le_mul ap (a.padded r h v y e u q c) (miss_pos _ _)
    (by unfold amplification;have := a.ok.up;positivity)).trans
  rw [mul_add]
  have pay := mul_le_mul_of_nonneg_right a.pp (add_nonneg (square_nn a.ok.ready w)
    (mul_nonneg a.ok.ready.lp.le (sub_nonneg.mpr v)))
  unfold Front.bound quoteAt bank Front.clock
  linarith only [pay,a.paid,mul_nonneg a.ok.pos
    (wall_pos V.D (size (Fin n)) ((V.S:ℝ)+1)).le,
    mul_nonneg (le_max_left 0 ((m:ℝ)-V.R+V.S)) (div_nonneg
      (annual_pos a.ok.up (zero_le_one.trans a.ok.pp)) a.ok.ready.Np.le)]

