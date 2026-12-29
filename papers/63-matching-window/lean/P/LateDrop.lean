module
public import P.LatePair

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n m j : ℕ} {w : Fin (n+3) → ℝ}
  {p : ℝ} {F : Type} [Field F] [Fintype F] {d : Fin (n+3) → Dist (Cell F)}

theorem Active.drop (a : Active G w) (r : G.Ok) (l : G.load j w ≤ 1)
    (e : Perm (Fin (n+3))) :
    G.charge j (dropWt e w) ≤ G.charge j w + (G.D.l+1/radius G.D) := by
  have t : G.D.massFee (dropWt e w) ≤ G.D.massFee w + 1/radius G.D := by
    rw [massFee,massFee,drop_total]
    have g : total w-total (dropWt e w) ≤ 3*G.D.B := by
      rw [drop_total]
      linarith only [a.max_w r (e 0),a.max_w r (e (Fin.succ 0)),a.max_w r (e (Fin.succ (Fin.succ 0)))]
    rw [drop_total] at g
    linarith only [mul_le_mul_of_nonneg_left g r.r.lp.le,r.toPlateau.charge]
  have q : energy G.D (dropWt e w) ≤ energy G.D w := by
    have := r.hp
    have := r.r.lp
    unfold energy squareFee
    gcongr
    exact drop_mono w e (fun i => i^2) (fun _ => sq_nonneg _)
  have g : excess (cutoff G.D) j (dropWt e w) ≤ excess (cutoff G.D) j w := by
    apply max_le_max le_rfl
    apply sub_le_sub_right
    exact drop_mono w e (fun i => ind (i < cutoff G.D)) (fun _ => ind_nonneg _)
  have y := r.load_le l g (by simp [size]) (by simp [size])
  unfold charge
  linarith only [t,q,y]

theorem Active.submatrix (a : Active G w) (r : G.Ok) (l : G.load j w ≤ 1)
    (q : ∀ e : Perm (Fin (n+3)), pr (entries (bareLaw (dropLaw e d) m)) Bad ≤
      p + G.charge j (dropWt e w))
    (e : Perm (Fin (n+3))) :
    pr (entries (smaller e (bareLaw d m))) Bad ≤
      p+G.charge j w + (G.D.l+1/radius G.D) :=
  (q e).trans (by linarith only [a.drop r l e])
