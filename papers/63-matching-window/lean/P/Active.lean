module
public import P.Relief

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n : ℕ} {w : Fin n → ℝ}

def energy (D : Data) (w : Fin n → ℝ) := 2*D.squareFee w/cutoff D
def charge (G : Stage) (M : ℝ) (w : Fin n → ℝ) :=
  G.D.massFee w + energy G.D w + G.load M w
def bound (G : Stage) (j : ℕ) (w : Fin n → ℝ) (m k : ℕ) :=
  G.amount (size (Fin n)) m (k+1) + G.charge j w

theorem Ok.energy_nn (r : G.Ok) (w : Fin n → ℝ) :
    0 ≤ energy G.D w := div_nonneg (mul_nonneg zero_le_two (square_nn r.r _)) r.hp.le

namespace Active

theorem square (a : Active G w) (r : G.Ok) :
    sqWt w ≤ cutoff G.D*G.D.N^2*G.D.l := by
  have q := a.sq
  rw [squareFee,div_le_iff₀ (mul_pos (sq_pos_of_pos r.r.Np) r.r.lp),← mul_assoc] at q
  exact q

theorem max_w (a : Active G w) (r : G.Ok) (i : Fin n) : w i ≤ G.D.B := by
  have q : (w i)^2 ≤ sqWt w :=
    single_le_sum (f:=fun j => (w j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact le_of_sq_le_sq (q.trans ((a.square r).trans r.width)) r.r.Bp.le

theorem half (a : Active G w) (r : G.Ok) : G.D.N/2 ≤ total w := by
  have g := a.mass
  rw [massFee] at g
  apply le_of_mul_le_mul_left _ r.r.lp
  linarith only [r.r.eq,g,r.r.big,r.r.top]

theorem total_pos (a : Active G w) (r : G.Ok) : 0 < total w :=
  (half_pos r.r.Np).trans_le (a.half r)

def weight (a : Active G w) (r : G.Ok) : Dist (Fin n) where
  wt i := w i/total w
  pos i := div_nonneg (by linarith [a.lower i]) (a.total_pos r).le
  total := by rw [← sum_div];exact div_self (a.total_pos r).ne'

theorem law (a : Active G w) (r : G.Ok) (i : Fin n) :
    total w * (a.weight r).wt i = w i := mul_div_cancel₀ _ (a.total_pos r).ne'

theorem mean_le (a : Active G w) (r : G.Ok) :
    avg (a.weight r) w ≤ 2*cutoff G.D*G.D.N*G.D.l := by
  have q : avg (a.weight r) w = sqWt w/total w := by
    simp only [avg,weight,sqWt,div_mul_eq_mul_div,← sum_div,pow_two]
  rw [q,div_le_iff₀ (a.total_pos r)]
  linarith only [a.square r,mul_le_mul_of_nonneg_left (a.half r)
    (mul_pos (mul_pos r.hp r.r.Np) r.r.lp).le]

theorem diagonal (a : Active G w) (r : G.Ok) :
    avg (a.weight r) (a.weight r).wt ≤ 4*cutoff G.D*G.D.l := by
  have q : avg (a.weight r) (a.weight r).wt = avg (a.weight r) w / total w := by
    simp only [avg,weight,← mul_div_assoc,← sum_div]
  rw [q,div_le_iff₀ (a.total_pos r)]
  linarith only [a.mean_le r,mul_le_mul_of_nonneg_left (a.half r) (mul_pos r.hp r.r.lp).le]

theorem tail_le (a : Active G w) (r : G.Ok) :
    exp (1/radius G.D-G.D.l*total w) ≤ G.D.u := by
  rw [Data.u,← exp_log r.r.Np,← exp_sub,exp_le_exp]
  have q := a.mass
  rw [massFee] at q
  linarith only [q,r.r.eq,r.r.form,
    div_le_self zero_le_one (show 1 ≤ radius G.D by linarith [r.x])]
