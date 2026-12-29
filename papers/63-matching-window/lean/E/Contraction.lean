module
public import E.Reduction

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} {D : Data}
  {w : Fin (n+2) → ℝ} {L : Laws F (n+2) m} {a ρ s : ℝ}

theorem collision_cost (p : Dist (Fin (n+2)))
    (r : Ready D) (z : Interior D w) (ha : 0 ≤ a)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤
      a + D.stock (reduceWt e w)) :
    avg (entries L) (fun X => coll p (feat X)) ≤
      a + blend p (D.pairFee w) + avg p p.wt := by
  have pair (i j : Fin (n+2)) : pr (entries L) (fun X => feat X i = feat X j) ≤
      a + D.pairFee w i j + ind (i=j) := by
    by_cases ne : i = j
    · subst j
      rw [yes rfl]
      exact (pr_le _ _).trans (le_add_of_nonneg_left (add_nonneg ha (pair_diag z r i)))
    rw [no ne,_root_.add_zero]
    obtain ⟨e,he,he'⟩ := pair_perm (Ne.symm ne)
    have b := h e
    rw [pair_actual,he,he',pr,← merge_avg] at b
    refine le_trans ?_ b
    apply avg_le
    intro X
    apply ind_mono
    intro g
    have y : Agree X ⊥ (e (Fin.succ 0)) (e 0) := by
      intro r
      rw [he,he',g.symm,sub_self]
      exact zero_mem _
    exact fun r hr => merge_mem X e y r hr
  have diag (i) : avg p (fun j => ind (i=j)) = p.wt i := by
    simp [avg,ind]
  unfold coll
  rw [avg_comm]
  have q (i) : avg (entries L) (fun X => avg p (fun j => ind (feat X i=feat X j))) ≤
      a + avg p (D.pairFee w i) + p.wt i := by
    rw [avg_comm]
    refine (avg_le p (pair i)).trans ?_
    rw [avg_add,avg_add,avg_const,diag]
  refine (avg_le p q).trans ?_
  rw [avg_add,avg_add,avg_const]
  exact le_rfl

theorem pair_bounds (r : Ready D) (z : Interior D w) (hp : 0 ≤ ρ)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤
      D.bill (reduceWt e w) m s + ρ) :
    avg (entries L) (fun X => coll (flat _) (feat X)) - ρ ≤
      D.left (size (Fin (n+2))) m s (D.stock w) + 1/size (Fin (n+2)) ∧
    avg (entries L) (fun X => coll (z.bias r) (feat X)) - ρ ≤
      D.right (size (Fin (n+2))) m s (D.stock w) := by
  let N := size (Fin (n+2))
  have a : 0 ≤ D.main (N-1) m s + ρ := add_nonneg (main_pos r (Nat.cast_nonneg _)) hp
  have u (e : Perm (Fin (n+2))) : pr (entries (mergeL e L)) Bad ≤
      D.main (N-1) m s + ρ + D.stock (reduceWt e w) := by
    rw [add_right_comm,show N-1 = size (Fin (n+1)) by simp [N,size];ring]
    exact h e
  constructor
  · have v : avg (flat (Fin (n+2))) (flat _).wt ≤ 1/N := avg_bound _ fun _ => le_rfl
    have g := collision_cost (flat _) r z a u
    unfold left
    change _ ≤ D.main (N-1) m s + D.stock w + 204*D.leak N + 1/N
    have b : blend (flat _) (D.pairFee w) ≤ D.stock w + 102*D.leak N := by
      rw [leak,← mul_div_assoc]
      exact uniform_pair r z
    linarith only [g,v,b,(show 0 < D.leak N from z.room.leak_pos r)]
  have g := collision_cost (z.bias r) r z a u
  change _ ≤ D.main (N-1) m s + D.stock w + 32*D.l
  linarith only [g,z.diagonal r,weighted_pair r z]
