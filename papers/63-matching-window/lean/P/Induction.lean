module
public import P.Regime

@[expose] public section
noncomputable section
namespace Expo.Poisson.Regime
open Finset Function Equiv Real Data
open scoped Classical
variable {G : Regime} {n m k : ℕ} {F : Type} [Field F] [Fintype F]

theorem walk {w : Fin (n+3) → ℝ} {d : Fin (n+3) → Dist (Cell F)}
    (r : G.Ok) (odd : (2:F) ≠ 0) (g : Arc F G.D.c) (ih : G.Claim F m)
    (h : ∀ i, Good G.p (w i) (d i)) (z : Interior G.D w) (e : m+1+k=n+3)
    (t : G.trend (size (Fin (n+3))) (k+1) ≤ 1) (u : risk G.D G.B w ≤ 1) :
    miss d (m+1) ≤ G.bound w (m+1) k := by
  let N := size (Fin (n+3))
  have j : 3 ≤ k := by
    have a := (r.excess (by positivity) t).big
    exact_mod_cast (show (3:ℝ) ≤ k by linarith)
  have next (x : ℝ) (q : N-3 ≤ x) : G.Within x := by
    unfold Within
    have a : G.D.C ≤ G.D.l*N := z.room.thick
    linarith only [a,mul_le_mul_of_nonneg_left q r.ready.lp.le]
  have y : (m:ℝ)+1 ≤ N := by
    simp only [N,size,Fintype.card_fin]
    exact_mod_cast (show m+1 ≤ n+3 by omega)
  have sp : 1 ≤ (k+1:ℝ) := by simp
  have v := r.transport z.room (Nat.cast_nonneg m) y sp t
  have q1 : size (Fin (n+2)) = N-1 := by simp [N,size];ring
  have q3 : size (Fin n) = N-3 := by simp [N,size]
  apply le_trans (mid_step (a:=G.amount (N-1) m (k+1))
    (b:=G.amount N m (k+1+1)) (c:=G.amount (N-3) m (k+1-2))
    r.ready z odd g r.low r.high r.decay h e j r.scale u
    (r.nonneg (Nat.cast_nonneg _) _ _) ?_ ?_ ?_)
  · unfold bound line
    rw [Nat.cast_succ,add_right_comm]
    exact add_le_add_left v _
  · intro f
    have a := ih (k:=k) (good_fuse f h) (z.toFits.merge f).sum
      (next _ (by rw [q1];linarith)) (by omega)
    rw [bound,q1] at a
    exact a
  · have a := ih (k:=k+1) h z.sum (next _ (by change N-3 ≤ N;linarith)) (by omega)
    rw [bound,Nat.cast_succ] at a
    exact a
  intro f
  have a := ih (k:=k-2) (good_drop h f) (z.toFits.drop f).sum
    (next _ (by rw [q3])) (by omega)
  rw [bound,q3,show ((k-2:ℕ):ℝ)+1 = (k:ℝ)+1-2 by
    rw [Nat.cast_sub (by omega : 2 ≤ k)];push_cast;ring] at a
  exact a

theorem middle (r : G.Ok) (odd : (2:F) ≠ 0) (g : Arc F G.D.c)
    (exit : G.Exit F) (m : ℕ) : Claim G F m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n k w d h b y e
    by_cases big : 1 ≤ G.bound w m k
    · exact (pr_le _ _).trans big
    have f : Fits G.D w := ⟨fun i => (h i).low,b⟩
    have a := stock_nn r.ready f
    have t := risk_nn (zero_le_one.trans r.scale) G.D w
    have q : 0 < G.trend (size (Fin n)) (k+1) := potential_pos _ _ _
    have u := meter_nn r.ready r.bp r.scale (Nat.cast_nonneg m) (size (Fin n))
    unfold bound line reserveJ amount at big ⊢
    have q1 : G.trend (size (Fin n)) (k+1) ≤ 1 := by linarith [r.ep]
    have q2 : G.D.stock w ≤ 1 := by linarith [r.ep]
    have q3 : risk G.D G.B w ≤ 1 := by linarith [r.ep]
    by_cases high : G.D.l*size (Fin n) < G.D.C
    · apply (exit h b y high e q1 (by unfold reserveJ;linarith [r.ep])).trans
      unfold reserveJ;linarith
    have z := stock_interior r.ready f (show Room G.D (size (Fin n)) from
      ⟨(size_le h).trans b,not_lt.mp high⟩) q2
    cases m with
    | zero =>
      have o : miss d 0 = 0 := by simp [miss,pr,clear,bad_empty]
      rw [o];linarith [r.ep]
    | succ m =>
      have l := z.room.floor r.ready
      simp only [size,Fintype.card_fin] at l
      obtain ⟨n,rfl⟩ : ∃ j, n=j+3 :=
        ⟨n-3,by have : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
                omega⟩
      exact walk r odd g (ih m (Nat.lt_succ_self m)) h z e q1 q3
