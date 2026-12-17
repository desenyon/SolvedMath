import EdgeClasses

/-! Delete zero rows and the two extreme rows. No edge leaves
the empty row in a weighted failure. Exactly the coatom edges are
lost at the other end. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x : V} {w : X → ℝ} {a : ℝ}

def middle (r : X → Finset V) (w : X → ℝ) :=
  univ.filter fun i => 0 < w i ∧ r i ≠ ∅ ∧ r i ≠ ground r

@[simp] theorem mem_middle {i : X} :
    i ∈ middle r w ↔ 0 < w i ∧ r i ≠ ∅ ∧ r i ≠ ground r := by simp [middle]

theorem mid_iff (b : Failure r w) (hx : x ∈ ground r) {i : X} (p : 0 < w i) :
    i ∈ starts r (middle r w) x ↔ i ∈ starts r univ x ∧ r i ≠ kept r x := by
  constructor
  · intro h
    obtain ⟨_,n,j,g,e⟩ := start_iff.mp h
    refine ⟨start_iff.mpr ⟨mem_univ _,n,j,mem_univ _,e⟩,fun z =>
      (mem_middle.mp g).2.2 ?_⟩
    rw [e,z,kept,insert_erase hx]
  rintro ⟨h,z⟩
  obtain ⟨_,n,j,_,e⟩ := start_iff.mp h
  have q : x ∈ r j := by rw [e];simp
  have l : r i ≠ ∅ := fun g => b.no_single hx ⟨j,by rw [e,g];rfl⟩
  have v : r i ≠ ground r := fun g => n (g.symm ▸ hx)
  have t : r j ≠ ground r := by
    intro a
    apply z
    rw [kept,← a,e,erase_insert n]
  have u : r i ⊆ r j := by rw [e];exact subset_insert _ _
  exact start_iff.mpr ⟨mem_middle.mpr ⟨p,l,v⟩,n,j,
    mem_middle.mpr ⟨p.trans_le (b.mass.inc u),ne_empty_of_mem q,t⟩,e⟩

theorem interior_sum (b : Failure r w) (hx : x ∈ ground r) :
    paired r w x = (∑ i ∈ starts r (middle r w) x, w i) + rebate r w x := by
  rw [paired_eq b.rows]
  have e (s : Finset X) : ∑ i ∈ s, w i = ∑ i, if i ∈ s then w i else 0 := by
    rw [← sum_filter]
    simp
  rw [e,e (starts r (middle r w) x),rebate,atRow,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (b.mass.pos i).eq_or_lt with z|p
  · simp [← z]
  simp only [mid_iff b hx p]
  by_cases h : r i = kept r x
  · have k : i ∈ starts r univ x := by
      obtain ⟨j,g⟩ := b.table.top
      exact start_iff.mpr ⟨mem_univ _,by rw [h];simp [kept],j,mem_univ _,
        by rw [h,kept,insert_erase hx,g]⟩
    simp [h,k]
  simp [h]

theorem middle_loss (b : Least r w) : (∑ i ∈ middle r w, w i) < size w := by
  obtain ⟨j,h⟩ := b.table.top
  have p := b.top_positive
  rw [← h,b.table.at_present] at p
  have n : j ∉ middle r w := fun k => (mem_middle.mp k).2.2 h
  have a := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ (insert j (middle r w))) (fun i _ _ => b.mass.pos i)
  rw [sum_insert n] at a
  exact (lt_add_of_pos_left _ p).trans_le a

theorem inside_need (b : Least r w) (c : Capped r w a) {D : Finset V} (sub : D ⊆ ground r) :
    (D.card:ℝ)*(size w - 2*a) + ∑ x ∈ D, rebate r w x ≤ inside r w (middle r w) D := by
  have u (x) (h : x ∈ D) : size w - 2*a + rebate r w x ≤
      ∑ i ∈ starts r (middle r w) x, w i := by
    have l := local_bound b c (sub h)
    rw [interior_sum b.toFailure (sub h)] at l
    linarith only [l]
  simpa only [inside,sum_add_distrib,sum_const,nsmul_eq_mul] using sum_le_sum u
end
end Frankl.Cube
