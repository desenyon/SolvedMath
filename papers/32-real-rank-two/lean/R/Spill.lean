module
public import R.Cells
@[expose] public section
noncomputable section
namespace Plane
open Finset
def spill (e : ℕ) : K := fun u v =>
  if u < 40 ∧ v < 40 then 0 else 2*entry (u+e) v*wt u
def allowance (e u : ℕ) : ℝ :=
  if u < 40 then edge e u else diag e u*wt u*wt u

theorem spill_sym (e u v : ℕ) : spill e u v = spill e v u := by
  unfold spill entry
  simp only [and_comm,show u+e+v=v+e+u by omega]
  split <;> ring

theorem spill_sum {n e : ℕ} (hn : 40 ≤ n) (he : e ≤ 1) (u : ℕ) :
    ∑ v ∈ range n, spill e u v ≤ allowance e u := by
  by_cases hu : u < 40
  · have a (v : ℕ) : spill e u v = 2*wt u*(entry (u+e) v -
        (if v ∈ range 40 then entry (u+e) v else 0)) := by
      simp only [spill,hu,true_and,mem_range]
      split <;> ring
    simp only [a,←mul_sum,sum_sub_distrib,←sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr (range_mono hn),allowance,hu,ite_true,edge]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (row_sum (u+e) n) le_rfl)
      (mul_nonneg (by norm_num) (wt_pos u).le)
  · simp only [spill,hu,false_and,ite_false,←sum_mul,←mul_sum,allowance,diag]
    have a := tail_cost u e (by omega) he
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (row_sum (u+e) n) (by norm_num : (0:ℝ) ≤ 2)).trans a)
      (wt_pos u).le

theorem defect_bound (near : Bool) (e u v : ℕ) (h : ¬(u < 40 ∧ v < 40)) :
    |defect near e u v| ≤ 2*fac (u+e+v) := by
  have hi : 40 ≤ u+v+e := by omega
  have a : |corr near (u+v+e)| ≤ fac (u+v+e) := by
    cases near
    · simp only [corr,Bool.false_eq_true,ite_false,show u+v+e ≠ 3 by omega,
        show u+v+e ≠ 2 by omega,abs_zero]
      exact (fp _).le
    · exact hc_bound _
  have b : |off e u v| ≤ fac (u+v+e) := by
    unfold off
    split
    next p =>
      subst v
      rw [ite_eq_right (by omega),abs_neg,abs_of_pos (fp _),two_mul]
    next p =>
      have r : (↑(u-v+(v-u):ℕ):ℝ) ≤ ↑(u+v+e-1:ℕ)+1 := by exact_mod_cast (by omega :
        u-v+(v-u) ≤ u+v+e-1+1)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (fp _).le)]
      refine (mul_le_mul_of_nonneg_right r (fp _).le).trans_eq ?_
      rw [←fac_succ,Nat.sub_add_cancel (by omega)]
  rw [defect,show u+e+v=u+v+e by omega,two_mul]
  refine (abs_sub _ _).trans (add_le_add b ?_)
  simpa [abs_mul,abs_pow] using a
end Plane
