module
public import P.MiddlePair

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {D : Data} {B a p : ℝ}
  {F : Type} [Field F] [Fintype F] {w : Fin (n+3) → ℝ}
  {d : Fin (n+3) → Dist (Cell F)}

def dropLaw (e : Perm (Fin (n+3))) (d : Fin (n+3) → Dist (Cell F)) :=
  fun i : Fin n => d (e i.succ.succ.succ)

theorem good_drop (h : ∀ i, Good p (w i) (d i)) (e : Perm (Fin (n+3))) :
    ∀ i, Good p (dropWt e w i) (dropLaw e d i) := fun _ => h _

theorem block_drop (r : Ready D) (z : Interior D w) (v : 0 ≤ p) (s : p ≤ 1/2)
    (l : D.l = rate p) (e : Perm (Fin (n+3))) (m : ℕ) :
    blocked p (total (dropWt e w)) m ≤ blocked p (total w) m +
      4/(D.l*size (Fin (n+3))) := by
  have t := z.toFits.drop e
  have nn : 0 ≤ total (dropWt e w) := sum_nonneg fun i _ => by linarith [t.lower i]
  have lo : total (dropWt e w) ≤ total w := by
    rw [drop_total]
    linarith only [z.lower (e 0),z.lower (e (Fin.succ 0)),z.lower (e (Fin.succ (Fin.succ 0)))]
  apply (blocked_le v s nn lo m).trans
  apply add_le_add_right
  have u : p ≤ 2*D.l := by rw [l,rate];nlinarith
  have y : total w-total (dropWt e w) ≤ 3*D.B := by
    rw [drop_total]
    linarith only [z.max r (e 0),z.max r (e (Fin.succ 0)),z.max r (e (Fin.succ (Fin.succ 0)))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left u zero_le_two) y
    (sub_nonneg.mpr lo) (by have := r.lp;positivity)).trans
  rw [le_div_iff₀ (r.Cp.trans_le z.room.thick)]
  linarith only [mul_le_mul_of_nonneg_left (z.room.upper r) (mul_pos r.lp r.Bp).le,r.charge]

theorem smaller_le (r : Ready D) (z : Interior D w) (v : 0 ≤ p) (s : p ≤ 1/2)
    (l : D.l = rate p) (h : ∀ i, Good p (w i) (d i))
    (bp : 1 ≤ B) (j : risk D B w ≤ 1)
    (b : ∀ e : Perm (Fin (n+3)), miss (dropLaw e d) m ≤ line D B a (dropWt e w))
    (e : Perm (Fin (n+3))) :
    pr (entries (smaller e (bareLaw d m))) Bad ≤
      line D B a w + blocked p (total w) m + (25+60*B)/(D.l*size (Fin (n+3))) := by
  change pr (entries (bareLaw (dropLaw e d) m)) Bad ≤ _
  rw [block_split (good_drop h e)]
  apply (add_le_add (b e) (block_drop r z v s l e m)).trans
  have g : singles (dropWt e w) ≤ singles w := drop_mono w e (fun x => ind (x=1)) (fun _ => ind_nonneg _)
  have t := risk_short r z bp j g (by simp [size]) (by simp [size])
  have u : 1/size (Fin (n+3)) ≤ 1/(D.l*size (Fin (n+3))) :=
    one_div_le_one_div_of_le (r.Cp.trans_le z.room.thick)
      (mul_le_of_le_one_left (size_pos _).le (by linarith [r.small]))
  have q := mul_le_mul_of_nonneg_left u (zero_le_one.trans bp)
  have y := triple_fee r z e
  unfold line reserveJ
  simp only [div_eq_mul_inv] at q y t ⊢
  linarith only [q,y,t]
