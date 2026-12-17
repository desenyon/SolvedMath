import Crown

/-! A necessary density bound in a least-ground weighted failure.
This is a statement about a hypothetical least failure, not a uniform
bound for every family. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V}

def adjusted (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) : ℝ :=
  if i.val = kept r x then 0 else upperAt r w x i / 2

theorem view_sub (i : Views r x) : i.val ⊆ kept r x := by
  obtain ⟨a,e⟩ := mem_traces.mp i.property
  rw [← e]
  exact inter_subset_right

theorem Least.adjusted_budget (b : Least r w) (l : Lowest r w x) :
    Allowance (traceRow r (kept r x)) (massAt r w x) (adjusted r w x) := by
  apply b.rows.budget
  · intro i
    unfold adjusted
    split
    · exact le_rfl
    exact div_nonneg (atRow_nonneg b.mass _) (by norm_num)
  intro i j s d
  obtain ⟨_,h,g,miss⟩ := b.rows.charge i j s d
  have nj : j.val ≠ kept r x := by
    intro e
    apply miss
    rw [e]
    exact b.coatom l
  have ni : i.val ≠ kept r x := by
    intro e
    apply nj
    exact Subset.antisymm (view_sub j) (fun y hy => s (show y ∈ i.val by rw [e];exact hy))
  simp only [adjusted,ni,nj,ite_eq_right,not_false_eq_true]
  linarith only [h,g]

theorem adjusted_sum (t : Table r) (w : X → ℝ) (hx : x ∈ ground r) :
    2*(∑ i, adjusted r w x i) = freq r w x - atRow r w (ground r) := by
  let top : Views r x := ⟨kept r x,by
    obtain ⟨i,e⟩ := t.top
    exact mem_traces.mpr ⟨i,by rw [view,e]⟩⟩
  have eq (i : Views r x) : 2 * adjusted r w x i =
      upperAt r w x i - (if i = top then atRow r w (ground r) else 0) := by
    by_cases h : i = top
    · subst i
      have e : top.val = kept r x := rfl
      simp [upperAt,adjusted,e,kept,insert_erase hx]
    have n : i.val ≠ kept r x := fun e => h (Subtype.ext e)
    simp [adjusted,n,h]
    ring
  rw [mul_sum]
  simp only [eq,sum_sub_distrib,sum_upperAt]
  simp

theorem Least.least_bound (b : Least r w) (l : Lowest r w x) :
    ∃ y ∈ kept r x, 2*size w + atRow r w (ground r) ≤
      4*freq r w y + freq r w x := by
  obtain ⟨y,hy,g⟩ := b.arbitrary l.1 (b.adjusted_budget l)
  exact ⟨y,hy,by linarith only [g,adjusted_sum b.table w l.1]⟩

theorem Least.two_fifths (b : Least r w) :
    ∃ y ∈ ground r, 2 * size w < 5 * freq r w y := by
  obtain ⟨x,l⟩ := b.table.lowest w
  obtain ⟨y,hy,q⟩ := b.least_bound l
  have h := (mem_erase.mp hy).2
  exact ⟨y,h,by linarith only [l.2 y h,b.top_positive,q]⟩
end
end Frankl
