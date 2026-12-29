module
public import P.Pair

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m k : ℕ} {F : Type} [Field F] [Fintype F]
  {p a : ℝ} {w : Fin (n+2) → ℝ} {d : Fin (n+2) → Dist (Cell F)}

theorem Early.enlarge {d : Fin n → Dist (Cell F)} {b : ℝ}
    (h : Early d m k a) (e : a ≤ b) : Early d m k b := by
  intro z g
  exact (h _ g).trans (mul_le_mul_of_nonneg_right e (pr_nonneg _ _))

theorem matched (e : Perm (Fin (n+2))) (h : ∀ i, Good p (w i) (d i))
    (v : 0 ≤ p) (u : p < 1) (b : Early (fuseLaw e d) m k a) :
    avg (table d m) (matchScore k (e (Fin.succ 0)) (e 0)) ≤
      a*pr (table d m) full + 4*(1-p)^m := by
  let c := min a 1
  have r : Early (fuseLaw e d) m k c := by
    unfold c
    rcases le_total a 1 with g|g
    · rw [min_eq_left g];exact b
    rw [min_eq_right g];exact early_unit _ le_rfl
  have y := avg_le (table d m) fun A => match_point e A k (min_le_right a 1)
  simp only [avg_sub,avg_add,avg_mul,solo_avg,fuse_avg e d (score k 0),
    fuse_avg e d (fun A => ind (full A))] at y
  have q := (le_abs_self _).trans (r 0 (Or.inr rfl))
  have t := mul_le_mul_of_nonneg_right (min_le_left a 1) (pr_nonneg (table d m) full)
  unfold pr at t q ⊢
  unfold c at q
  linarith only [y,q,t,solo_le (h (e 0)) m v u,solo_le (h (e (Fin.succ 0))) m v u]

def collision [NeZero n] (k : ℕ) (A : Arr (Cell F) n m) :=
  ind (cover A) * (coll (flat (Fin n)) (feat (value A)) - rho F k)

theorem collision_eq [NeZero n] (d : Fin n → Dist (Cell F)) (m k : ℕ) :
    avg (table d m) (collision k) =
      blend (flat _) (fun i j => avg (table d m) (matchScore k i j)) := by
  have u (i : Fin n) := avg_comm (flat (Fin n)) (table d m) (matchScore k i)
  simp only [blend,u]
  rw [avg_comm (flat _) (table d m)]
  apply avg_eq
  intro A
  simp only [matchScore,avg_mul,avg_sub,avg_const,collision,coll]

theorem all_pairs (h : ∀ i, Good p (w i) (d i))
    (v : 0 ≤ p) (u : p < 1) (g : Fin (n+2) → Fin (n+2) → ℝ)
    (l : ∀ i, 0 ≤ g i i)
    (b : ∀ e : Perm (Fin (n+2)), Early (fuseLaw e d) m k (g (e (Fin.succ 0)) (e 0))) :
    avg (table d m) (collision k) ≤ blend (flat _) g * pr (table d m) full +
      4*(1-p)^m + 1/size (Fin (n+2)) := by
  let f := flat (Fin (n+2))
  have y (i j : Fin (n+2)) : avg (table d m) (matchScore k i j) ≤
      g i j * pr (table d m) full + 4*(1-p)^m + ind (i=j) := by
    by_cases s : i=j
    · subst j
      rw [yes rfl]
      refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (l i) (pr_nonneg _ _))
        (by have := sub_pos.mpr u;positivity)) (avg_bound _ ?_)
      intro A
      rw [matchScore,yes rfl]
      exact (mul_le_of_le_one_right (ind_nonneg _) (sub_le_self _ (rho_range F k).1)).trans
        (ind_le_one _)
    obtain ⟨e,e1,e2⟩ := pair_perm s
    rw [no s,_root_.add_zero,← e1,← e2]
    exact matched e h v u (b e)
  have q := avg_le f fun i => avg_le f (y i)
  have diag (i) : avg f (fun j => ind (i=j)) = 1/size (Fin (n+2)) := by
    simp [avg,ind,f,flat]
  simp only [avg_add,avg_rmul,avg_const,diag] at q
  rw [collision_eq]
  exact q
