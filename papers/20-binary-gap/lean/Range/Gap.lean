module
public import Range.Interval
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
noncomputable section
namespace BinaryRange
open Finset

def overhead (n : ℕ) := 19 + 6 * Nat.log 2 (n+3)

theorem reach (n : ℕ) (hn : 0 < n) (z : ℕ) (hz : z≤(n-overhead n).factorial) :
    Realized (Fin n) z := by
  by_cases ht : n≤overhead n
  · rw [Nat.sub_eq_zero_of_le ht,Nat.factorial_zero] at hz
    exact small n hn _ (by omega) ((show (z:ℤ) ≤ 1 by omega).trans (one_le_pow₀ (by decide)))
  let h := 2*((n-overhead n+1)/2)
  have he : n-overhead n ≤ h := by unfold h;omega
  have hk : h + 18 + 6 * Nat.log 2 (n+3) ≤ n := by unfold h; unfold overhead at ht ⊢;omega
  have h1 : h+3 ≤ 2^(Nat.log 2 (n+3)+1) :=
    (show h+3≤n+3 by omega).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have h2 : capacity h ≤ 2^(n-h-1) := by
    have h3 : 2048*(h+3)^6 ≤ 2^(n-h-1) := by
      calc
        _ ≤ 2^11*(2^(Nat.log 2 (n+3)+1))^6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
        _ = 2^(11+(Nat.log 2 (n+3)+1)*6) := by rw [← pow_mul, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    unfold capacity
    exact_mod_cast h3
  apply interval n h (by unfold h;omega) (by omega) h2 _ (by omega)
  have hp : 1≤32*((h:ℤ)+3)^6 := by
    have : 1≤((h:ℤ)+3)^6 := one_le_pow₀ (by omega)
    omega
  have hf : (z:ℤ)≤fac h := by unfold fac;exact_mod_cast hz.trans (Nat.factorial_le he)
  exact hf.trans (le_mul_of_one_le_left (fac_pos h).le hp)

theorem max_perm {n : ℕ} {z : ℤ} (h : Realized (Fin n) z) : z≤fac n := by
  obtain ⟨A,hA,rfl⟩ := h
  rw [Matrix.permanent]
  have e (σ : Equiv.Perm (Fin n)) : ∏ i,A (σ i) i ≤ 1 := by
    by_cases h : ∀ i, A (σ i) i=1
    · simp [h]
    push Not at h
    obtain ⟨i,h⟩ := h
    have := (hA (σ i) i).resolve_left h
    rw [← mul_prod_erase _ _ (mem_univ i),this,zero_mul]
    exact zero_le_one
  exact (sum_le_sum (s:=univ) (fun σ _ => e σ)).trans (by simp [Fintype.card_perm,fac])

theorem exists_gap (n : ℕ) : ∃ z : ℕ, 0<z ∧ ¬ Realized (Fin n) z := by
  refine ⟨n.factorial+1,by omega,fun h => ?_⟩
  have := max_perm h
  unfold fac at this
  omega

open Classical in
def gap (n : ℕ) := Nat.find (exists_gap n)

theorem gap_spec (n : ℕ) : 0<gap n ∧ ¬ Realized (Fin n) (gap n) ∧
    ∀ z : ℕ, 0<z → z<gap n → Realized (Fin n) z := by
  classical
  have e := Nat.find_spec (exists_gap n)
  refine ⟨e.1,e.2,fun z hz hlt => ?_⟩
  by_contra h
  exact (Nat.not_le_of_lt hlt) (Nat.find_min' (exists_gap n) ⟨hz,h⟩)

theorem finite_bounds (n : ℕ) (hn : 0<n) :
    (n-overhead n).factorial < gap n ∧ gap n ≤ n.factorial + 1 := by
  obtain ⟨_,hg,h⟩ := gap_spec n
  constructor
  · exact lt_of_not_ge fun e => hg (reach n hn _ e)
  · by_contra! hlt
    have := max_perm (h (n.factorial+1) (by omega) hlt)
    unfold fac at this
    omega

end BinaryRange
