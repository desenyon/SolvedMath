module
public import P.Active

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n : ℕ} {w : Fin n → ℝ} {T : Finset (Fin n)}

def pairCost (D : Data) (w : Fin n → ℝ) (i j : Fin n) :=
  4/(cutoff D*D.N^2*D.l)*w i*w j

theorem energy_merge {w : Fin (n+2) → ℝ} (D : Data) (e : Perm (Fin (n+2))) :
    energy D (reduceWt e w) = energy D w + pairCost D w (e 0) (e (Fin.succ 0)) := by
  rw [energy,energy,squareFee,squareFee,reduce_sq,pairCost]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cost_mean (D : Data) (w : Fin n → ℝ) (p : Dist (Fin n)) :
    blend p (pairCost D w) = 4/(cutoff D*D.N^2*D.l)*(avg p w)^2 := by
  unfold blend pairCost
  simp only [avg_mul,avg_rmul,pow_two,mul_assoc]

theorem cost_upper (r : G.Ok) (a : Active G w) (p : Dist (Fin n)) (b : ℝ)
    (q : avg p w ≤ b) :
    blend p (pairCost G.D w) ≤ 4/(cutoff G.D*G.D.N^2*G.D.l)*b^2 := by
  have t : 0 ≤ avg p w := avg_nonneg _ fun i => by linarith [a.lower i]
  have := r.hp
  have := r.r.lp
  rw [cost_mean];gcongr

theorem Active.tiltCost (a : Active G w) (r : G.Ok) :
    blend (a.weight r) (pairCost G.D w) ≤ 16*cutoff G.D*G.D.l := by
  apply (cost_upper r a _ _ (a.mean_le r)).trans
  have := r.hp
  have := r.r.lp
  have := r.r.Np
  exact le_of_eq (by field_simp;ring)

theorem Sample.flatCost [Nonempty T] (u : Sample G w T) (r : G.Ok) (a : Active G w) :
    blend (random T) (pairCost G.D w) ≤ 4*rateCost G.D := by
  have np := size_pos T
  have q : avg (random T) w ≤ G.D.N*(G.D.C*G.D.l) := by
    rw [random,focus,push_avg,flat_sum,div_le_iff₀ np]
    have y : ∑ i : T, w i.val ≤ G.D.N :=
      (subsum Subtype.val_injective w (fun i => by linarith [a.lower i])).trans a.sum
    linarith only [y,mul_le_mul_of_nonneg_left u.wide r.r.Np.le]
  apply (cost_upper r a _ _ q).trans
  have := r.r.lp
  have := r.r.Np
  have := r.r.Cp
  rw [cutoff,rateCost]
  field_simp
  nlinarith [r.r.big]
