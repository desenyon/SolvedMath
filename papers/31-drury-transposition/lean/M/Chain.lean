module
public import M.Charge

@[expose] public section
noncomputable section
namespace Remainder
open Finset
variable [Start] {n l : ℕ}

abbrev Rings (l : ℕ) := ↥(Icc first l)

theorem bounds (s : Rings l) : 1 ≤ s.val ∧ s.val ≤ l :=
  ⟨first_one.trans (mem_Icc.mp s.property).1,(mem_Icc.mp s.property).2⟩

theorem chain_nat (h : Scale n l) (v w : ℕ → ℕ)
    (hw : ∀ s ∈ Icc first l, v s+w s ≤ s)
    (hv : ∀ s ∈ Icc first l, v s+w s = 0 ∨ s ≤ 2*v s+w s)
    (k : ℕ) (hk : k ≤ l) :
    billRatio n (∑ s ∈ Icc first k, v s) (∑ s ∈ Icc first k, w s) *
      (∏ s ∈ Icc first k, height n l s ^ w s)^2 ≤
      fac n * (∏ s ∈ Icc first k, slice l s (v s) (w s))^2 := by
  induction k with
  | zero => simp [Icc_eq_empty_of_lt (by have := first_one; omega : 0 < first),billRatio,pairCost,charge,fac]
  | succ k ih =>
    by_cases hz : first ≤ k+1
    case neg => simp [Icc_eq_empty_of_lt (lt_of_not_ge hz),billRatio,pairCost,charge,fac]
    have hh : k+1 ∈ Icc first l := mem_Icc.mpr ⟨hz,hk⟩
    let a := ∑ s ∈ Icc first k, v s
    let b := ∑ s ∈ Icc first k, w s
    let P := ∏ s ∈ Icc first k, height n l s ^ w s
    let Q := ∏ s ∈ Icc first k, slice l s (v s) (w s)
    have tt : a+b+(v (k+1)+w (k+1)) ≤ tri (k+1) := by
      have e : (∑ s ∈ Icc first (k+1), (v s+w s)) ≤ tri (k+1) :=
        sum_le_sum fun s hs => hw s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans hk⟩)
      rw [sum_Icc_succ_top hz,sum_add_distrib] at e
      exact e
    have e := bill_step h hz hk (hw _ hh) (hv _ hh) tt
    rw [sum_Icc_succ_top hz,sum_Icc_succ_top hz,prod_Icc_succ_top hz,prod_Icc_succ_top hz]
    calc
      _ = billRatio n (a+v (k+1)) (b+w (k+1)) * (height n l (k+1) ^ w (k+1))^2 * P^2 := by
        unfold a b P
        ring
      _ ≤ billRatio n a b * slice l (k+1) (v (k+1)) (w (k+1))^2 * P^2 :=
        mul_le_mul_of_nonneg_right e (sq_nonneg _)
      _ = billRatio n a b * P^2 * slice l (k+1) (v (k+1)) (w (k+1))^2 := by ring
      _ ≤ fac n * Q^2 * slice l (k+1) (v (k+1)) (w (k+1))^2 :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (sq_nonneg _)
      _ = _ := by unfold Q; ring

theorem chain (h : Scale n l) (v w : Rings l → ℕ)
    (hw : ∀ s, v s+w s ≤ s.val)
    (hv : ∀ s, v s+w s = 0 ∨ s.val ≤ 2*v s+w s) :
    billRatio n (∑ s, v s) (∑ s, w s) *
      (∏ s, height n l s.val ^ w s)^2 ≤
      fac n * (∏ s, slice l s.val (v s) (w s))^2 := by
  let lift := fun (f : Rings l → ℕ) (s : ℕ) => if hs : s ∈ Icc first l then f ⟨s,hs⟩ else 0
  have aux (f : Rings l → ℕ) (s : Rings l) : lift f s.val = f s := dite_eq_left s.property
  have e := chain_nat h (lift v) (lift w)
    (fun s hs => by simp only [lift,dite_eq_left hs]; exact hw ⟨s,hs⟩)
    (fun s hs => by simp only [lift,dite_eq_left hs]; exact hv ⟨s,hs⟩) l le_rfl
  simp only [←sum_coe_sort (Icc first l), ←prod_coe_sort (Icc first l)] at e
  simpa only [aux] using e

end Remainder
