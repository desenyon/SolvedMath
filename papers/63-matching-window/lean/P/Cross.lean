module
public import P.Boundary

@[expose] public section
noncomputable section
namespace Expo.Poisson.Boundary
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Regime} {S : Stage} {E : Data} {δ s x : ℝ}
  {n : ℕ} {w : Fin n → ℝ}

theorem trend (r : Boundary G S E δ) (y : G.Within x) (s : ℝ) :
    S.trend x s ≤ G.trend x s := by
  have u := r.ok.ready
  have p := u.lp
  have q := u.Np
  have a : S.a*volume G.D ≤ G.a*x^2/G.D.N := by
    have o : 0 ≤ G.D.C-3*G.D.l := by linarith [u.small,u.big]
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ o y 2) r.ok.ap.le
    unfold volume
    field_simp
    linarith only [r.scale,b]
  have j : S.levelAt x ≤ signal G.D G.a G.b x := by
    rw [Stage.levelAt,r.eq,r.power,signal,mul_assoc S.a,← mul_assoc S.a]
    exact add_le_add_right (mul_le_mul_of_nonneg_right a (exp_pos _).le) _
  have h : 0 < G.b := by linarith [r.ok.bp]
  rw [Stage.trend,r.power,Regime.trend,potential,potential,exp_le_exp,heightB,heightB]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (sub_le_sub_right (log_le_log (r.last.ok.num x) j) _) _) h.le

theorem charge_le (r : Boundary G S E δ) (y : G.Within (size (Fin n)))
    (h : ∀ i, 1 ≤ w i) (q : mom w 4 ≤ S.W) (j : ℕ) :
    S.charge j w ≤ G.D.stock w + stageFee S := by
  have a := r.last.ok
  have i : (cutoff S.D)^4 ≥ 0 := by positivity
  have e : S.load j w ≤ stageFee S := by
    have t : S.discount (size (Fin n)) ≤ S.γ*exp (-(S.D.C-41)/100) := by
      unfold Stage.discount
      apply mul_le_mul_of_nonneg_left _ a.gp
      rw [exp_le_exp,r.eq]
      unfold Regime.Within at y
      linarith only [y,r.ok.ready.small,le_max_right 0 (G.D.l*size (Fin n)-40)]
    have b : excess (cutoff S.D) j w ≤ (cutoff S.D)^4*S.W :=
      max_le (mul_nonneg i a.wp) ((sub_le_self _ (Nat.cast_nonneg _)).trans
        ((light_le a.hp h).trans (mul_le_mul_of_nonneg_left q i)))
    rw [stageFee,mul_assoc (_*_)]
    exact mul_le_mul t b (le_max_left _ _) (mul_nonneg a.gp (exp_pos _).le)
  have b : Stage.energy S.D w ≤ S.D.squareFee w := by
    rw [Stage.energy,div_le_iff₀ a.hp,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [a.x,a.xh]) (square_nn a.r w)
  rw [Stage.charge,← r.eq,stock]
  linarith only [b,e,thin_nn a.r w]

theorem exit {F : Type} [Field F] [Fintype F] (r : Boundary G S E δ)
    (odd : (2:F) ≠ 0) (g : Arc F E.c) : G.Exit F := by
  intro n m k w d h mass y high e low fee
  have z := r.ok.ready
  have f : Fits G.D w := ⟨fun i => (h i).low,mass⟩
  have c := risk_nn (zero_le_one.trans r.ok.scale) G.D w
  have t : G.D.thinFee w ≤ 1 := by
    unfold reserveJ stock at fee
    linarith [mass_nn z f,square_nn z w]
  have u : risk G.D G.B w ≤ 1 := by unfold reserveJ at fee;linarith [stock_nn z f]
  have np : 0 < size (Fin n) := by
    unfold Regime.Within at y
    exact pos_of_mul_pos_right (by linarith [z.small,z.big] : 0 < G.D.l*size (Fin n)) z.lp.le
  have q := r.few np high.le t
  have b := r.single_cap np high.le u
  obtain ⟨j,hj⟩ := count_as_nat (fun i => w i=1)
  change singles w = j at hj
  have v : S.Range w j := by
    refine ⟨⟨f.lower,by rw [r.eq];exact mass⟩,by rw [r.eq];exact high.le,?_,q,hj.le⟩
    rw [r.eq]
    unfold Regime.Within at y
    linarith only [y,r.step,z.lp]
  have gap : (j:ℝ)+1/S.γ+volume S.D/S.D.C+2 ≤ S.a*volume S.D*exp (-S.ε) := by
    rw [r.eq];linarith only [r.gap,b,hj]
  have w1 := r.last.apply odd g gap m (k:=k) (d:=d) (by rw [r.law];exact h) v e
  rw [block_split h] at w1
  have a1 : 0 ≤ blocked G.p (total w) m := by
    rw [blocked,← live_prob h];exact sub_nonneg.mpr (pr_le _ _)
  have j1 : (m:ℝ) ≤ S.D.C/S.D.l := by
    rw [r.eq]
    apply le_trans _ (size_upper z high.le)
    simp [size,← e]
  unfold Stage.bound Stage.amount at w1
  unfold reserveJ
  linarith only [w1,a1,r.budget,c,r.trend y (k+1),r.charge_le y f.lower q j,
    mul_le_mul_of_nonneg_right j1 r.last.ok.fee]
