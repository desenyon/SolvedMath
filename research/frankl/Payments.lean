import LimitCases

/-! Accounting for an increasing map which takes each negative
row to a positive one. Count exactly how many rows it charges. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] [DecidableEq X]
    {r : X → Finset V} {w : X → ℝ}

def requests (r : X → Finset V) (y : V) (f : X → X) (j : X) :=
  (univ.filter fun i => y ∉ r i).filter fun i => f i = j

theorem request_iff {y : V} {f : X → X} {i j : X} :
    i ∈ requests r y f j ↔ y ∉ r i ∧ f i = j := by simp [requests]

def credit (r : X → Finset V) (y : V) (f : X → X) (j : X) : ℝ :=
  (if y ∈ r j then 1 else 0) - ((requests r y f j).card:ℝ)

theorem count_cost (m : Mass r w) (y : V) (f : X → X)
    (h : ∀ i, r i ⊆ r (f i)) :
    ∑ j, credit r y f j * w j ≤ score r w y := by
  let s := univ.filter fun i => y ∉ r i
  have e (j : X) : (∑ i ∈ requests r y f j, w i) ≤
      ((requests r y f j).card:ℝ)*w j := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [← (request_iff.mp hi).2]
    exact m.inc (h i)
  have u : (∑ i ∈ s, w i) ≤ ∑ j, ((requests r y f j).card:ℝ)*w j := by
    rw [← sum_fiberwise s f w]
    exact sum_le_sum fun j _ => e j
  have v : score r w y = (∑ j, (if y ∈ r j then (1:ℝ) else 0)*w j) - ∑ i ∈ s, w i := by
    unfold s
    rw [score,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases z : y ∈ r i <;> simp [sign,z]
  rw [v]
  simp only [credit,sub_mul,sum_sub_distrib]
  exact sub_le_sub le_rfl u

theorem credit_of_absent {y : V} {f : X → X} {j : X}
    (h : ∀ i, y ∈ r (f i)) (m : y ∉ r j) : credit r y f j = 0 := by
  have e : requests r y f j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i k
    exact m ((request_iff.mp k).2 ▸ h i)
  simp [credit,e,m]
end
end Frankl.Palette
