module
public import P.EnergyCost

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n m j : ℕ} {w : Fin (n+2) → ℝ} {T : Finset (Fin (n+2))}
  {p : ℝ} {F : Type} [Field F] [Fintype F] {d : Fin (n+2) → Dist (Cell F)}

theorem pair_diag (r : G.Ok) (a : Active G w) (i : Fin (n+2)) :
    0 ≤ pairCost G.D w i i := by
  have := r.r.lp
  have := r.hp
  have : 0 < w i := by linarith [a.lower i]
  unfold pairCost;positivity

theorem Sample.average [Nonempty T] (u : Sample G w T) (r : G.Ok) (a : Active G w)
    (h : singles w ≤ j)
    (q : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      p + G.charge j (reduceWt e w)) :
    off (size T) (cpAvg d m (random T)) ≤ p+G.charge j w+8*rateCost G.D := by
  let f := fun i k => p+G.D.massFee w+energy G.D w+pairCost G.D w i k+G.selectLoad j w i k
  have v : 2 ≤ size T := by
    have z : Slope G.D G.D.K (size T) := ⟨r.toPlateau,le_rfl,u.wide⟩
    linarith [z.pace.hp]
  rw [show (8:ℝ)*rateCost G.D = 2*(4*rateCost G.D) by ring]
  refine pair_off (random T) f ?_ ?_ (focus_diag Subtype.val_injective) v
    (mul_nonneg (by norm_num) r.tp.le) ?_
  · intro i
    unfold charge f
    linarith only [selectLoad_diag r j w i,pair_diag r a i]
  · intro e
    apply (q e).trans
    unfold charge f
    rw [massFee,reduce_total,energy_merge,← massFee]
    linarith only [selectLoad_merge r a j e]
  have b := u.flatCost r a
  have s := u.saving r h
  unfold blend at b s ⊢
  unfold f charge
  simp only [avg_add,avg_const]
  linarith only [b,s]

theorem Active.tilted (a : Active G w) (r : G.Ok) (pp : 0 ≤ p)
    (l : G.load j w ≤ 1)
    (q : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      p + G.charge j (reduceWt e w)) :
    cpAvg d m (a.weight r) ≤ p+G.charge j w+21*(cutoff G.D*G.D.l) := by
  let f := fun i k => p+G.charge j w+G.D.l+pairCost G.D w i k
  have g (i) : 0 ≤ f i i := by
    have y := add_nonneg (add_nonneg (mass_nn r.r a.toFits) (r.energy_nn w)) (r.load_nn j w)
    exact add_nonneg (add_nonneg (add_nonneg pp y) r.r.lp.le) (pair_diag r a i)
  have f1 (e : Perm (Fin (n+2))) : pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      f (e 0) (e (Fin.succ 0)) := by
    apply (q e).trans
    have u := r.load_le l (excess_mono a.lower e _ _)
      (by rw [size_next n];linarith) (by rw [size_next n];linarith)
    unfold f charge
    rw [massFee,reduce_total,energy_merge,← massFee]
    linarith only [u]
  apply (pair_value (a.weight r) f g f1).trans
  have b := a.tiltCost r
  have y := le_mul_of_one_le_left r.r.lp.le (show 1 ≤ cutoff G.D by linarith [r.x,r.xh])
  unfold blend at b ⊢
  unfold f
  simp only [avg_add,avg_const]
  linarith only [b,y,a.diagonal r]
