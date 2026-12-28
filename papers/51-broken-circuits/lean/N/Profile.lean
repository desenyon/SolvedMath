module
public import N.Bound

@[expose] public section
noncomputable section
namespace Binary
open Finset
open scoped Classical

def vol (d t : ℕ) := ∑ j ∈ range (t+1), Nat.choose d j

theorem size_eq (d t : ℕ) (u : t ≤ d) : (smallSets d t).card = vol d t := by
  let f := fun j : ℕ => if j ≤ t then (1:ℕ) else 0
  have h := sum_powerset_apply_card (x:=univ (α:=Fin d)) f
  simp only [card_univ,Fintype.card_fin,smul_eq_mul,f,mul_ite,mul_one,mul_zero] at h
  rw [← sum_filter,← sum_filter] at h
  have a : (range (d+1)).filter (fun j => j ≤ t) = range (t+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [a,sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem profile {d t k : ℕ} (h : OrderedCover (geom (Space d)) k) (l : t < d) :
    2^d ≤ 1 + vol d t + k*(d-(t+1)) := by
  rw [← size_eq _ _ l.le]
  exact size_bound h l
