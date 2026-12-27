module
public import M.Step

@[expose] public section
noncomputable section
namespace Remainder
open Finset
variable {n l : ℕ}

abbrev Rings (l : ℕ) := ↥(Icc 1 l)

theorem bounds (s : Rings l) : 1 ≤ s.val ∧ s.val ≤ l := mem_Icc.mp s.property

theorem chain_nat (h : Scale n l) (v w : ℕ → ℕ)
    (hw : ∀ s ∈ Icc 1 l, v s+w s ≤ s)
    (hv : ∀ s ∈ Icc 1 l, v s+w s = 0 ∨ s ≤ 2*v s+w s)
    (k : ℕ) (hk : k ≤ l) :
    ratio n (∑ s ∈ Icc 1 k, v s) (∑ s ∈ Icc 1 k, w s) *
      (∏ s ∈ Icc 1 k, height n l s ^ w s)^2 ≤
      fac n * (∏ s ∈ Icc 1 k, slice l s (v s) (w s))^2 := by
  induction k with
  | zero => simp [ratio,fac]
  | succ k ih =>
    have hz : 1 ≤ k+1 := by omega
    have hh : k+1 ∈ Icc 1 l := mem_Icc.mpr ⟨hz,hk⟩
    let a := ∑ s ∈ Icc 1 k, v s
    let b := ∑ s ∈ Icc 1 k, w s
    let P := ∏ s ∈ Icc 1 k, height n l s ^ w s
    let Q := ∏ s ∈ Icc 1 k, slice l s (v s) (w s)
    have tt : a+b+(v (k+1)+w (k+1)) ≤ tri (k+1) := by
      have e : (∑ s ∈ Icc 1 (k+1), (v s+w s)) ≤ tri (k+1) :=
        sum_le_sum fun s hs => hw s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans hk⟩)
      rw [sum_Icc_succ_top hz,sum_add_distrib] at e
      exact e
    have e := ratio_step h hz hk (hv _ hh) tt
    rw [sum_Icc_succ_top hz,sum_Icc_succ_top hz,prod_Icc_succ_top hz,prod_Icc_succ_top hz]
    calc
      _ = ratio n (a+v (k+1)) (b+w (k+1)) * (height n l (k+1) ^ w (k+1))^2 * P^2 := by
        unfold a b P
        ring
      _ ≤ ratio n a b * slice l (k+1) (v (k+1)) (w (k+1))^2 * P^2 :=
        mul_le_mul_of_nonneg_right e (sq_nonneg _)
      _ = ratio n a b * P^2 * slice l (k+1) (v (k+1)) (w (k+1))^2 := by ring
      _ ≤ fac n * Q^2 * slice l (k+1) (v (k+1)) (w (k+1))^2 :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (sq_nonneg _)
      _ = _ := by unfold Q; ring

theorem chain (h : Scale n l) (v w : Rings l → ℕ)
    (hw : ∀ s, v s+w s ≤ s.val)
    (hv : ∀ s, v s+w s = 0 ∨ s.val ≤ 2*v s+w s) :
    ratio n (∑ s, v s) (∑ s, w s) *
      (∏ s, height n l s.val ^ w s)^2 ≤
      fac n * (∏ s, slice l s.val (v s) (w s))^2 := by
  let lift := fun (f : Rings l → ℕ) (s : ℕ) => if hs : s ∈ Icc 1 l then f ⟨s,hs⟩ else 0
  have aux (f : Rings l → ℕ) (s : Rings l) : lift f s.val = f s := dite_eq_left s.property
  have e := chain_nat h (lift v) (lift w)
    (fun s hs => by simp only [lift,dite_eq_left hs]; exact hw ⟨s,hs⟩)
    (fun s hs => by simp only [lift,dite_eq_left hs]; exact hv ⟨s,hs⟩) l le_rfl
  simp only [←sum_coe_sort (Icc 1 l), ←prod_coe_sort (Icc 1 l)] at e
  simpa only [aux] using e

end Remainder
