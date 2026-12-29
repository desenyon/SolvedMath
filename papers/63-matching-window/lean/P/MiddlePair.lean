module
public import P.Risk

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {D : Data} {B a p : ℝ}
  {F : Type} [Field F] [Fintype F] {w : Fin (n+2) → ℝ}
  {d : Fin (n+2) → Dist (Cell F)}

def reserveJ (D : Data) (B : ℝ) (w : Fin n → ℝ) := D.stock w + risk D B w

def line (D : Data) (B a : ℝ) (w : Fin n → ℝ) := a + reserveJ D B w

theorem bare_pair (h : ∀ i, Good p (w i) (d i))
    (b : ∀ e : Perm (Fin (n+2)), miss (fuseLaw e d) m ≤ line D B a (reduceWt e w))
    (e : Perm (Fin (n+2))) :
    pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      line D B a (reduceWt e w) + blocked p (total w) m := by
  rw [block_split (good_fuse e h),reduce_total]
  exact add_le_add_left (b e) _

theorem plain_pair (r : Ready D) (z : Interior D w) (bp : 0 ≤ B)
    (b : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      line D B a (reduceWt e w) + p) :
    off (size (Fin (n+2))) (cpAvg d m (flat _)) ≤
      line D B a w+p+2*((102+64*B)*D.leak (size (Fin (n+2)))) := by
  let N := size (Fin (n+2))
  let f := fun i j => a+p+D.pairFee w i j+(risk D B w+64*B*D.leak N)+shift (fluct D B w) i j
  have y : 0 ≤ D.leak N := (z.room.leak_pos r).le
  have v : 0 ≤ 64*B*D.leak N := by positivity
  refine pair_off (flat _) f ?_ ?_ (avg_const (flat _) _) (by linarith [z.room.floor r])
    (show 0 ≤ (102+64*B)*D.leak N by positivity) ?_
  · intro i
    simp only [f,shift,ite_true,_root_.add_zero,line,reserveJ]
    linarith only [diag_stock r z i,v]
  · intro e
    apply (b e).trans
    unfold line reserveJ f
    rw [pair_actual]
    linarith only [risk_merge r z bp e]
  have t := shift_zero (fluct_mean D B w)
  have q : blend (flat _) (D.pairFee w) ≤ D.stock w + 102*D.leak N := by
    rw [leak,← mul_div_assoc];exact uniform_pair r z
  unfold blend at t q ⊢
  unfold f line reserveJ
  simp only [avg_add,avg_const]
  linarith only [t,q]

theorem tilted_pair (r : Ready D) (z : Interior D w) (bp : 1 ≤ B)
    (j : risk D B w ≤ 1) (ap : 0 ≤ a) (pp : 0 ≤ p)
    (b : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      line D B a (reduceWt e w) + p) :
    cpAvg d m (z.bias r) ≤ line D B a w+p+(32+60*B)*D.l := by
  let N := size (Fin (n+2))
  let c := a+p+risk D B w+60*B/N
  have o : 0 ≤ B := by linarith
  have np : 0 < N := size_pos _
  have cp : 0 ≤ c := by
    have := risk_nn o D w
    unfold c;positivity
  have h (e : Perm (Fin (n+2))) :
      pr (entries (mergeL e (bareLaw d m))) Bad ≤ c+D.stock (reduceWt e w) := by
    rw [bare_fuse]
    apply (b e).trans
    have v : singles (reduceWt e w) ≤ singles w := by
      rw [single_merge z.lower];exact sub_le_self _ (add_nonneg (ind_nonneg _) (ind_nonneg _))
    have t := risk_short r z bp j v (by rw [size_next n];linarith) (by rw [size_next n];linarith)
    unfold line reserveJ c N
    linarith only [t]
  have e : 1/N ≤ D.l := by rw [div_le_iff₀ np];unfold N;linarith [z.room.lower r]
  have t := mul_le_mul_of_nonneg_left e o
  apply (collision_cost (z.bias r) r z cp h).trans
  unfold line reserveJ c
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t,z.diagonal r,weighted_pair r z]
