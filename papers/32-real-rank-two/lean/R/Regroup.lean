module
public import R.Delete
@[expose] public section
noncomputable section
namespace Plane
open Finset

theorem pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, f (2*i)) + (∑ i ∈ range n, f (2*i+1)) = ∑ j ∈ range (2*n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ _ (2*n+1),sum_range_succ _ (2*n),
      sum_range_succ _ n,sum_range_succ _ n,←ih]
    ring

variable {n : ℕ} (F : K) (hf : ∀ k i, 2*n ≤ i ∨ 2*n+i ≤ 2*k → F k i = 0)
include hf

theorem one_side {e : ℕ} (he : e ≤ 1) :
    (∑ u ∈ range n, ∑ v ∈ range n, F (u+v+e) (2*u+e)) =
      ∑ k ∈ range (2*n), ∑ u ∈ range n, if 2*u+e ≤ 2*k then F k (2*u+e) else 0 := by
  rw [sum_comm (s:=range (2*n))]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  trans ∑ v ∈ range n, ∑ k ∈ range (2*n), if k = u+v+e then F k (2*u+e) else 0
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : 2*u+e ≤ 2*k
  · rw [ite_eq_left h]
    have z (v : ℕ) : k = u+v+e ↔ v = k-(u+e) := by omega
    simp only [z,sum_ite_eq',mem_range]
    split
    · rfl
    · exact (hf k _ (Or.inr (by omega))).symm
  · simp [h,show ∀ v, k ≠ u+v+e by intro v; omega]

theorem regroup :
    (∑ u ∈ range n, ∑ v ∈ range n, F (u+v+0) (2*u+0)) +
    (∑ u ∈ range n, ∑ v ∈ range n, F (u+v+1) (2*u+1)) =
      ∑ k ∈ range (2*n), ∑ i ∈ range (2*k+1), F k i := by
  rw [one_side F hf (by decide : 0 ≤ 1),one_side F hf (by decide : 1 ≤ 1),←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_zero]
  refine (pairs (fun i => if i ≤ 2*k then F k i else 0) n).trans ?_
  by_cases h : 2*k+1 ≤ 2*n
  · rw [←sum_subset (f:=fun i => if i ≤ 2*k then F k i else 0) (range_mono h) (by
      intro i _ hi
      rw [mem_range] at hi
      exact ite_eq_right (by omega))]
    exact sum_congr rfl fun i hi => ite_eq_left (by rw [mem_range] at hi; omega)
  · rw [←sum_subset (f:=F k) (range_mono (by omega : 2*n ≤ 2*k+1)) (by
      intro i _ hi
      rw [mem_range] at hi
      exact hf k i (Or.inl (by omega)))]
    exact sum_congr rfl fun i hi => ite_eq_left (by rw [mem_range] at hi; omega)
end Plane
