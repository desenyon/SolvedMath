import Switch

/-! Split the charges for a decrease that crosses y. An endpoint
only needs its full price if it must also pay without a partner. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ} {x y : V}

def needs (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) : Prop :=
  if y ∈ i.val then ∃ j : Views r x, j.val ⊆ i.val ∧ y ∈ j.val ∧ massAt r w x i < massAt r w x j
  else ∃ j : Views r x, i.val ⊆ j.val ∧ y ∉ j.val ∧ massAt r w x j < massAt r w x i

def refund (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) : ℝ :=
  if needs r w x y i then 0 else price r w x y i

def shared (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) : ℝ :=
  price r w x y i - refund r w x y i / 2

def savings (r : X → Finset V) (w : X → ℝ) (x y : V) : ℝ := ∑ i, refund r w x y i

theorem Rows.refund_bounds (b : Rows r w) (y : V) (i : Views r x) :
    0 ≤ refund r w x y i ∧ refund r w x y i ≤ price r w x y i := by
  have h := (b.price_ok x y).pos i
  unfold refund
  split <;> simp [h]

theorem Rows.savings_pos (b : Rows r w) (x y : V) : 0 ≤ savings r w x y :=
  sum_nonneg fun i _ => (b.refund_bounds y i).1

theorem Rows.share_ok (b : Rows r w) (x y : V) :
    Allowance (traceRow r (kept r x)) (massAt r w x) (shared r w x y) := by
  apply b.budget
  · intro i
    unfold shared
    obtain ⟨p,h⟩ := b.refund_bounds y i
    linarith only [p,h]
  intro i j s d
  obtain ⟨_,l,g,n⟩ := b.charge i j s d
  have o : Original r x i := present (b.pair_of_drop i.property j.property s d).base
  have z : ¬Original r x j := n
  have pi := (b.price_ok x y).pos i
  have pj := (b.price_ok x y).pos j
  have ri := (b.refund_bounds y i).2
  have rj := (b.refund_bounds y j).2
  unfold shared
  by_cases e : y ∈ i.val
  · have f := s e
    have a : price r w x y j = upperAt r w x j := by simp [price,z,f]
    have h : needs r w x y j := by
      rw [needs,ite_eq_left f]
      exact ⟨i,s,e,d⟩
    have u : refund r w x y j = 0 := by simp [refund,h]
    linarith only [pi,ri,a,u,l,g]
  have a : price r w x y i = upperAt r w x i := by simp [price,o,e]
  by_cases f : y ∈ j.val
  · have k : price r w x y j = upperAt r w x j := by simp [price,z,f]
    linarith only [ri,rj,k,a,l,g]
  have h : needs r w x y i := by
    rw [needs,ite_eq_right e]
    exact ⟨j,s,f,d⟩
  have u : refund r w x y i = 0 := by simp [refund,h]
  linarith only [pj,rj,a,u,l]

theorem Least.gain (b : Least r w) (hx : x ∈ ground r) (hy : y ∈ kept r x) :
    ∃ z ∈ kept r x,
    3*size w + savings r w x y + score (lowerRow r x) (testWeight r w x) y ≤
        freq r w x + 2*freq r w y + 4*freq r w z := by
  obtain ⟨z,hz,h⟩ := b.arbitrary hx (b.rows.share_ok x y)
  simp only [shared,sum_sub_distrib,div_eq_mul_inv,← sum_mul] at h
  refine ⟨z,hz,?_⟩
  unfold savings
  linarith only [h,price_sum b.mass hy]

theorem Least.fine (b : Least r w) (hx : x ∈ ground r) :
    ∃ y ∈ kept r x, ∃ z ∈ kept r x,
      3*size w + savings r w x y ≤ freq r w x + 2*freq r w y + 4*freq r w z := by
  obtain ⟨y,hy,h⟩ := b.lower_wins hx
  obtain ⟨z,hz,g⟩ := b.gain hx hy
  exact ⟨y,hy,z,hz,by linarith only [h,g]⟩
end
end Frankl
