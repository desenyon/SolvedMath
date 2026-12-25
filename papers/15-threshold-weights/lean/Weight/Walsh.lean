module

public import Weight.Step

@[expose] public section
namespace Weight
open Finset
variable {K : Type*} [DecidableEq K]

def sg (a : Finset K) (i : K) : ℝ := if i ∈ a then -1 else 1

def wal (a s : Finset K) : ℝ := ∏ i ∈ s, sg a i

theorem wal_abs (a s : Finset K) : |wal a s| = 1 := by
  simp [wal, sg]

theorem wal_empty (s : Finset K) : wal ∅ s = 1 := by simp [wal, sg]

variable [Fintype K]

theorem orthogonal (a b : Finset K) :
    ∑ s : Finset K, wal a s * wal b s = if a = b then (2:ℝ) ^ Fintype.card K else 0 := by
  have eq : ∑ s : Finset K, wal a s * wal b s =
      ∏ i : K, (sg a i * sg b i + 1) := by
    rw [prod_add (fun i => sg a i * sg b i) (fun _ => (1:ℝ)),powerset_univ]
    simp [wal, prod_mul_distrib]
  rw [eq]
  split
  next h =>
    subst b
    have hs (i : K) : sg a i * sg a i + 1 = 2 := by
      unfold sg
      split <;> norm_num
    simp [hs]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ a ↔ i ∈ b) := by
      by_contra! he
      exact h (Finset.ext he)
    apply prod_eq_zero (mem_univ i)
    unfold sg
    split <;> split <;> first | norm_num1; done | tauto

def cone (a s : Finset K) : ℝ := if a ⊆ s then 1 else 0

theorem cone_eval (a b : Finset K) :
    ∑ s, wal b s * cone a s =
    ∏ i : K, (sg b i + if i ∈ a then (0 : ℝ) else 1) := by
  rw [prod_add (sg b) (fun i => if i ∈ a then (0 : ℝ) else 1), powerset_univ]
  refine sum_congr rfl fun s _ => congrArg (wal b s * ·) ?_
  unfold cone
  split
  next h =>
    symm
    exact prod_eq_one fun i hi => ite_eq_right fun hm => (mem_sdiff.mp hi).2 (h hm)
  next h =>
    obtain ⟨i,ha,hs⟩ := not_subset.mp h
    symm
    apply prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hs⟩)
    simp [ha]

theorem cone_zero (a b : Finset K) (h : ¬b ⊆ a) :
    ∑ s, wal b s * cone a s = 0 := by
  rw [cone_eval]
  obtain ⟨i,hb,ha⟩ := not_subset.mp h
  apply prod_eq_zero (mem_univ i)
  simp [sg,ha,hb]

theorem cone_diag (a : Finset K) :
    |∑ s, wal a s * cone a s| = (2:ℝ) ^ (Fintype.card K - a.card) := by
  rw [cone_eval, Finset.abs_prod]
  have h (i : K) : |sg a i + if i ∈ a then (0 : ℝ) else 1| =
      if i ∈ (univ \ a) then (2:ℝ) else 1 := by
    by_cases hm : i ∈ a <;> norm_num [sg,hm]
  simp_rw [h]
  rw [prod_ite_mem,univ_inter,prod_const,card_sdiff_of_subset (subset_univ a),card_univ]

def signBit (e : Bool) : ℝ := if e then 1 else -1

noncomputable def probe (a : Finset K) (e : Bool) (s : Finset K) : ℝ :=
  (1 + signBit e * wal a s) / 2

omit [Fintype K] in
theorem probe_bit (a : Finset K) (e : Bool) (s : Finset K) :
    probe a e s = 0 ∨ probe a e s = 1 := by
  have h := wal_abs a s
  rcases eq_or_eq_neg_of_abs_eq h with h|h <;> cases e <;> norm_num [probe,signBit,h]

theorem probe_eval (a b : Finset K) (e : Bool) :
    ∑ s, wal b s * probe a e s =
    ((if b = ∅ then (2:ℝ) ^ Fintype.card K else 0) +
      signBit e * (if b = a then (2:ℝ) ^ Fintype.card K else 0))/2 := by
  rw [← orthogonal b a, ← orthogonal b ∅, mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [probe, wal_empty]
  ring

theorem probe_zero (a b : Finset K) (e : Bool) (h : ¬b ⊆ a) :
    ∑ s, wal b s * probe a e s = 0 := by
  rw [probe_eval, ite_eq_right (show b ≠ ∅ from by rintro rfl; exact h (empty_subset a)),
    ite_eq_right (show b ≠ a from by rintro rfl; exact h Subset.rfl)]
  ring

theorem probe_signed (a b : Finset K) :
    ∑ e : Bool, signBit e * (∑ s, wal b s * probe a e s) =
    if b = a then (2:ℝ) ^ Fintype.card K else 0 := by
  simp only [Fintype.sum_bool, probe_eval, signBit, ite_true, Bool.false_eq_true, ite_false]
  ring

end Weight
