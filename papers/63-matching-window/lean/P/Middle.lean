module
public import P.Scalar

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {n m k : ℕ}
  {D : Data} {w : Fin (n+3) → ℝ} {a b c B p : ℝ} {d : Fin (n+3) → Dist (Cell F)}

theorem triple_avg (odd : (2:F) ≠ 0)
    (small : ∀ e : Perm (Fin (n+3)), pr (entries (smaller e (bareLaw d m))) Bad ≤ a) :
    16/(size (Fin (n+3)))^4 *
      avg (entries (bareLaw d m)) (fun X => triples (Expo.extra X)) ≤
      16/size (Fin (n+3))*a + 48/(size (Fin (n+3)))^2 := by
  have j := extra_mean odd (bareLaw d m) small
  simp only [size,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 16/((n+3:ℕ):ℝ)^4)).trans
  field_simp
  exact le_of_eq (by ring)

theorem mid_step (r : Ready D) (z : Interior D w) (odd : (2:F) ≠ 0)
    (g : Arc F D.c) (v : 0 ≤ p) (s : p ≤ 1/2) (l : D.l = rate p)
    (h : ∀ i, Good p (w i) (d i)) (e : m+1+k=n+3) (hk : 3 ≤ k)
    (bp : 1 ≤ B) (j : risk D B w ≤ 1) (ap : 0 ≤ a)
    (pair : ∀ e : Perm (Fin (n+3)), miss (fuseLaw e d) m ≤ line D B a (reduceWt e w))
    (more : miss d m ≤ line D B b w)
    (small : ∀ e : Perm (Fin (n+3)), miss (dropLaw e d) m ≤ line D B c (dropWt e w)) :
    miss d (m+1) ≤ line D B (move D (size (Fin (n+3))) (k+1) a b c) w +
      errors D B (size (Fin (n+3))) := by
  have t := raw_step r z odd g l h e hk
  rw [block_split h (m+1)] at t
  have y := bare_pair h pair
  have q : 0 ≤ blocked p (total w) m := by
    rw [blocked,← live_prob h]
    exact sub_nonneg.mpr (pr_le _ _)
  have u := (block_split h m).le.trans (add_le_add_left more _)
  have trp := triple_avg odd (smaller_le r z v s l h bp j small)
  exact settle r z.room (by simp : 1 ≤ (k+1:ℝ)) (zero_le_one.trans bp)
    (plain_pair r z (zero_le_one.trans bp) y) (tilted_pair r z bp j ap q y)
    u trp (abatement r z v s l h m) t
