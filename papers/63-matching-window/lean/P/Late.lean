module
public import P.LateDrop

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {D : Data} {h s : ℝ}

theorem pass_cost (z : Slope D s h) :
    fuseFrac D.l (radius D) s*(8*rateCost D) +
    fog (radius D)*(21*(cutoff D*D.l)) +
    16/h*(D.l+1/radius D)+48/h^2 ≤ 1000*rateCost D := by
  have q := mul_le_mul_of_nonneg_right z.pace.offers.2.1 z.tp.le
  have t := z.per
  have j := z.jump
  have e := z.diag
  simp only [div_eq_mul_inv] at t j e ⊢
  linarith only [q,t,j,e,z.fog_eq,z.tp]

theorem pass_settle {A J a b c f g v x : ℝ}
    (z : Slope D s h)
    (m1 : f ≤ a+J+8*rateCost D)
    (m2 : g ≤ a+J+21*(cutoff D*D.l))
    (m3 : v ≤ b+J)
    (m4 : x ≤ 16/h*(c+J+(D.l+1/radius D))+48/h^2)
    (step : A ≤ fuseFrac D.l (radius D) s*f + fog (radius D)*g +
      (birth D.l (radius D) s-16/h)*v + D.u + x + D.t) :
    A ≤ pass D s h a b c + 1000*rateCost D + D.u + D.t + J := by
  have i := mul_le_mul_of_nonneg_left m1 z.pace.offers.1
  have j := mul_le_mul_of_nonneg_left m2 z.pace.bound.1
  have k := mul_le_mul_of_nonneg_left m3 (sub_nonneg.mpr z.pace.offers.2.2.1)
  have y := congrArg (fun t => t*(a+J)) (Pace.equality D.l (radius D) s)
  unfold pass
  linarith only [i,j,k,y,m4,step,pass_cost z]

namespace Stage
variable {G : Stage} {n m j k : ℕ} {w : Fin (n+3) → ℝ} {T : Finset (Fin (n+3))}
  {F : Type} [Field F] [Fintype F] {d : Fin (n+3) → Dist (Cell F)}

theorem late_step [Nonempty T] (r : G.Ok) (a : Active G w) (u : Sample G w T)
    (odd : (2:F) ≠ 0) (h : ∀ i, Good G.p (w i) (d i))
    (e : m+1+k=n+3) (q : singles w ≤ j) (l : G.load j w ≤ 1)
    (z : Slope G.D (k+1) (size T)) (y : LargeS G.b (k+1))
    (low : G.trend (size (Fin (n+3))) (k+1) ≤ 1)
    (pair : ∀ e : Perm (Fin (n+3)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      G.bound j (reduceWt e w) m k)
    (more : pr (entries (bareLaw d m)) Bad ≤ G.bound j w m (k+1))
    (drop : ∀ e : Perm (Fin (n+3)), pr (entries (bareLaw (dropLaw e d) m)) Bad ≤
      G.bound j (dropWt e w) m (k-2)) :
    pr (entries (bareLaw d (m+1))) Bad ≤ G.bound j w (m+1) k := by
  let N := size (Fin (n+3))
  have q1 : size (Fin (n+2)) = N-1 := by simp [N,size];ring
  have q3 : size (Fin n) = N-3 := by simp [N,size]
  have hk : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith [y.big])
  have eq : ((k-2:ℕ):ℝ)+1 = (k:ℝ)+1-2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)];push_cast;ring
  simp only [bound,q1] at pair
  simp only [bound,q3,eq] at drop
  rw [bound,Nat.cast_succ] at more ⊢
  have x := select_step (u.pool r a) z.pace (a.law r) h r.decay e
    (a.tail_le r) z.concentration
  have g := pick_three (u.pool r a).inj odd (bareLaw d m) (a.submatrix r l drop)
  have t := pass_settle z (u.average r a q pair)
    (a.tilted r (r.nonneg (Nat.cast_nonneg _) _ _) l pair) more g x
  exact t.trans (add_le_add_left (r.drift z y low m) _)
