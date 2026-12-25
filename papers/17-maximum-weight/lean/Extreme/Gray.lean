module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Extreme
open Finset

def word (B : ℕ) : (m : ℕ) → ℕ → Fin m → ZMod B
  | 0, _ => Fin.elim0
  | m+1, t => Fin.cons ((t:ZMod B) - ↑(t/B)) (word B m (t/B))

variable {B m t u : ℕ}

theorem total (hb : 0 < B) (ht : t < B^m) : ∑ i, word B m t i = (t:ZMod B) := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero] at ht
    rw [show t = 0 by omega]
    simp
  | succ m ih =>
    have h : t/B < B^m := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ])
    rw [Fin.sum_univ_succ]
    simp only [word,Fin.cons_zero,Fin.cons_succ,ih h,sub_add_cancel]

theorem unique (hb : 0 < B) (ht : t < B^m) (hu : u < B^m)
    (h : word B m t = word B m u) : t = u := by
  induction m generalizing t u with
  | zero => simp only [pow_zero] at ht hu;omega
  | succ m ih =>
    have he : (t:ZMod B) = u := by rw [← total hb ht,← total hb hu,h]
    have hr : t%B = u%B := (ZMod.natCast_eq_natCast_iff t u B).mp he
    have hq : t/B = u/B := by
      apply ih ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ]))
        ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ]))
      funext i
      simpa only [word,Fin.cons_succ] using congrFun h i.succ
    exact (Nat.mod_add_div t B).symm.trans (by rw [hr,hq,Nat.mod_add_div])

theorem one_change (B m t : ℕ) :
    ∃ i : ℕ, ∀ j : Fin m, j.val ≠ i → word B m t j = word B m (t+1) j := by
  induction m generalizing t with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ m ih =>
    by_cases hd : B ∣ t+1
    · obtain ⟨i,hi⟩ := ih (t/B)
      refine ⟨i+1,?_⟩
      intro j
      cases j using Fin.cases with
      | zero =>
        intro _
        simp only [word,Fin.cons_zero,Nat.succ_div,ite_eq_left hd,Nat.cast_add,Nat.cast_one]
        abel
      | succ j =>
        intro hj
        simpa only [word,Fin.cons_succ,Nat.succ_div,ite_eq_left hd] using
          hi j (by simpa using hj)
    · refine ⟨0,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp [word,Nat.succ_div,hd]

theorem on_line (hb : 0 < B) (ht : t < B^m) (hu : u < B^m)
    (hc : (u:ZMod B) = t) (i : ℕ)
    (h : ∀ j : Fin m, j.val ≠ i → word B m u j = word B m t j) : u = t := by
  have he : ∑ j, word B m u j = ∑ j, word B m t j := by rw [total hb ht,total hb hu,hc]
  apply unique hb hu ht
  funext j
  by_cases hj : j.val = i
  · have eq : ∑ l ∈ univ.erase j, word B m u l = ∑ l ∈ univ.erase j, word B m t l := by
      apply sum_congr rfl
      intro l hl
      apply h
      exact fun hli => (mem_erase.mp hl).1 (Fin.ext (hli.trans hj.symm))
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase univ (word B m t) (mem_univ j),eq] at he
    exact add_right_cancel he
  · exact h j hj

end Extreme
