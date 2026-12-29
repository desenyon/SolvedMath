module
public import P.LastPrice

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {E : Data} {n m k j i : ℕ} {w : Fin n → ℝ} {v : Fin i → ℝ}

theorem Range.thick (z : G.Range w j) (r : G.Ok) (h : Trim (cutoff G.D) w v) :
    1 ≤ G.D.C*G.D.l*size (Fin i) := by
  have a := (light_le r.hp z.lower).trans (mul_le_mul_of_nonneg_left z.few
    (by positivity : 0 ≤ (cutoff G.D)^4))
  have y : G.D.l*G.D.C ≤ 1 := small_product r.r |>.trans' (mul_le_mul_of_nonneg_left
    (r.r.top) r.r.lp.le)
  rw [h.count]
  linarith only [r.ep,y,r.rare,mul_le_mul_of_nonneg_left z.lowerX r.r.Cp.le,
    mul_le_mul_of_nonneg_left a (mul_pos r.r.Cp r.r.lp).le]

theorem Range.light (z : G.Range w j) (r : G.Ok) (small : G.D.l*size (Fin n) < G.ε)
    (ep : G.ε ≤ 1) (gp : 0 < G.γ) (fee : G.charge j w ≤ 1) :
    lightCount (cutoff G.D) w ≤ (j:ℝ)+1/G.γ := by
  have u : G.load j w ≤ 1 := (le_add_of_nonneg_left
    (add_nonneg (mass_nn r.r z.toFits) (r.energy_nn w))).trans fee
  rw [load,discount,max_eq_left (by linarith : G.D.l*size (Fin n)-40 ≤ 0),
    neg_zero,zero_div,exp_zero,mul_one,mul_comm,← le_div_iff₀ gp] at u
  linarith only [(le_max_right _ _).trans u]

theorem Range.space (z : G.Range w j) (r : G.Ok) (small : G.D.l*size (Fin n) < G.ε)
    (ep : G.ε ≤ 1) (gp : 0 < G.γ) (fee : G.charge j w ≤ 1)
    (low : G.trend (size (Fin n)) (k+1) ≤ 1) (e : m+k=n)
    (h : Trim (cutoff G.D) w v)
    (gap : (j:ℝ)+1/G.γ+volume G.D/G.D.C+2 ≤ G.a*volume G.D*exp (-G.ε)) :
    m < i ∧ volume G.D/G.D.C ≤ ((i-m:ℕ):ℝ)+1 := by
  have a := z.light r small ep gp fee
  have y := (r.control z.start (by positivity) low).2.2
  have t := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg small.le)) (mul_pos r.ap r.vol).le
  have q := h.count
  simp only [size,Fintype.card_fin,← e,Nat.cast_add] at q
  have b : (m:ℝ) + volume G.D/G.D.C + 1 ≤ i := by linarith only [a,y,t,q,gap]
  have o : m < i := by
    exact_mod_cast (show (m:ℝ) < i by linarith only [b,div_pos r.vol r.r.Cp])
  rw [Nat.cast_sub o.le]
  exact ⟨o,by linarith only [b]⟩

def cost (G : Stage) (E : Data) :=
  lastWall G.D E + lastFund E + lastThin G.D E + G.D.l*(cutoff G.D)^5*G.W

theorem Range.cost (z : G.Range w j) (r : G.Ok)
    (t : Rescale G.D E G.p) (u : G.W ≤ G.D.C*volume G.D)
    (h : Trim (cutoff G.D) w v) (mi : m < i)
    (s : volume G.D/G.D.C ≤ ((i-m:ℕ):ℝ)+1) :
    E.bill (shrunk (cutoff G.D) v) m (((i-m:ℕ):ℝ)+1) ≤ G.cost E + G.charge j w := by
  have q := z.thick r h
  have b := light_le r.hp z.lower
  have a : size (Fin i) ≤ size (Fin n) := h.count.le.trans (sub_le_self _
    (sum_nonneg fun _ _ => ind_nonneg _))
  have y := t.wall (by simp) s q ((mul_le_mul_of_nonneg_left a r.r.lp.le).trans z.start)
  have e := t.thin (h.mom.trans (z.few.trans u)) q
  have o := t.fits z.sum h
  have p : 0 < size (Fin i) := pos_of_mul_pos_right (zero_lt_one.trans_le q)
    (mul_pos r.r.Cp r.r.lp).le
  have j1 : size (Fin i) ≤ E.N := by
    apply le_trans _ o.sum
    simpa [size,total] using sum_le_sum (s:=univ) fun i _ => o.lower i
  have f := fund_cap t.ready (Nat.cast_nonneg m)
    (show (m:ℝ) ≤ size (Fin i) by simp [size,mi.le]) p j1
  have l := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left z.few
    (by positivity : 0 ≤ (cutoff G.D)^4))) (mul_pos r.r.lp r.hp).le
  unfold bill main stock Stage.cost charge
  linarith only [y,e,f,l,t.mass z.sum h,t.energy h,r.load_nn j w]
