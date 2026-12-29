module
public import P.SampleSet

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n : ℕ} {m x i M : ℝ} {w : Fin n → ℝ}

def discount (G : Stage) (x : ℝ) := G.γ*exp (-(max 0 (G.D.l*x-40))/100)
def load (G : Stage) (M : ℝ) (w : Fin n → ℝ) :=
  G.discount (size (Fin n)) * excess (cutoff G.D) M w

theorem Ok.discount_nn (r : G.Ok) (x : ℝ) : 0 ≤ G.discount x :=
  mul_nonneg r.gp (exp_pos _).le

theorem Ok.load_nn (r : G.Ok) (M : ℝ) (w : Fin n → ℝ) : 0 ≤ G.load M w :=
  mul_nonneg (r.discount_nn _) (le_max_left _ _)

theorem Ok.discount_le (r : G.Ok) (x : ℝ) (lo : 0 ≤ i) (hi : i ≤ 3) :
    G.discount (x-i) ≤ (1+i*G.D.l/50)*G.discount x := by
  have p := r.r.lp
  have t : max 0 (G.D.l*x-40) ≤ max 0 (G.D.l*(x-i)-40)+i*G.D.l := by
    apply max_le (add_nonneg (le_max_left _ _) (mul_nonneg lo p.le))
    linarith only [le_max_right (0:ℝ) (G.D.l*(x-i)-40)]
  have a : 0 ≤ i*G.D.l/100 := by positivity
  have b : i*G.D.l/100 ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right hi p.le,r.r.small]
  have y : exp (i*G.D.l/100) ≤ 1+i*G.D.l/50 := by
    linarith only [exp_short a b,mul_le_mul_of_nonneg_right b a]
  rw [discount,discount,mul_left_comm (1+_)]
  apply mul_le_mul_of_nonneg_left _ r.gp
  exact (exp_ratio (b:=i*G.D.l/100) (by linarith only [t])).trans
    (mul_le_mul_of_nonneg_right y (exp_pos _).le)

theorem Ok.forward (r : G.Ok) (x : ℝ) :
    G.discount x ≤ G.discount (x-1) := by
  unfold discount
  have := r.r.lp
  apply mul_le_mul_of_nonneg_left _ r.gp
  rw [exp_le_exp]
  gcongr
  all_goals linarith [r.r.lp]

theorem Ok.load_le {k : ℕ} {v : Fin k → ℝ} (r : G.Ok)
    (h : G.load M w ≤ 1) (l : excess (cutoff G.D) M v ≤ excess (cutoff G.D) M w)
    (lo : size (Fin k) ≤ size (Fin n)) (hi : size (Fin n)-3 ≤ size (Fin k)) :
    G.load M v ≤ G.load M w + G.D.l := by
  have t := r.discount_le (size (Fin n)) (sub_nonneg.mpr lo)
    (by linarith : size (Fin n)-size (Fin k) ≤ 3)
  rw [sub_sub_cancel] at t
  have q := (mul_le_mul_of_nonneg_left l (r.discount_nn (size (Fin k)))).trans
    (mul_le_mul_of_nonneg_right t (show 0 ≤ excess (cutoff G.D) M w from le_max_left _ _))
  rw [mul_assoc (1+_)] at q
  apply q.trans
  change (1+_)*G.load M w ≤ _
  have e := mul_le_mul (show size (Fin n)-size (Fin k) ≤ 3 by linarith) h
    (r.load_nn M w) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left e r.r.lp.le,r.r.lp]
