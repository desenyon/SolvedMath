module
public import E.Cap

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv Data
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n : ℕ} {D : Data}
  {w : Fin (n+2) → ℝ} {L : Laws F (n+2) m} {A C t : ℝ}

theorem collision_cost (p : Dist (Fin (n+2)))
    (ha : 0 ≤ A) (ht : 0 ≤ t)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤
      A + t * D.spill (w (e 0)) (w (e (Fin.succ 0)))) :
    avg (entries L) (fun X => coll p (feat X)) ≤
      A + t * D.damage w p + avg p p.wt := by
  have a (i j : Fin (n+2)) : pr (entries L) (fun X => feat X i = feat X j) ≤
      A + t * D.spill (w i) (w j) + ind (i=j) := by
    by_cases ne : i = j
    · rw [yes ne]
      exact (pr_le _ _).trans (le_add_of_nonneg_left
        (add_nonneg ha (mul_nonneg ht (spill_nn _ _ _))))
    rw [no ne,_root_.add_zero]
    obtain ⟨e,he,he'⟩ := pair_perm (Ne.symm ne)
    have b := h e
    rw [he,he',pr,← merge_avg] at b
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
  have z (i) : avg (entries L) (fun X => avg p (fun j => ind (feat X i=feat X j))) ≤
      A + t * avg p (fun j => D.spill (w i) (w j)) + p.wt i := by
    rw [avg_comm]
    refine (avg_le p (a i)).trans ?_
    rw [avg_add,avg_add,avg_const,avg_mul,diag]
  refine (avg_le p z).trans ?_
  rw [avg_add,avg_add,avg_const,avg_mul]
  exact le_rfl

theorem pair_bounds (r : Ready D) (z : Interior D w) (ha : 0 ≤ A) (ht : 0 ≤ t)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤
      A + t * D.spill (w (e 0)) (w (e (Fin.succ 0)))) :
    avg (entries L) (fun X => coll (flat _) (feat X)) ≤
        A + t * (1/(D.e^2*D.B)) + 1/((n+2:ℕ):ℝ) ∧
    avg (entries L) (fun X => coll (z.bias r) (feat X)) ≤
        A + t * D.B + 2*D.B/D.N := by
  constructor
  · refine (collision_cost _ ha ht h).trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (z.damage_le r) ht)) ?_)
    apply avg_bound
    intro i
    simp [flat,size]
  refine (collision_cost _ ha ht h).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (z.damage_max r _) ht)) ?_)
  exact avg_bound _ (z.bias_le r)
