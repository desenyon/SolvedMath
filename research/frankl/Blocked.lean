import Partners

/-! Rows on which x can be adjoined, while z is absent and cannot
be adjoined. Double additions are paid for by distinct x-edges
whose lower endpoints contain z. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x z : V}

def blocked (r : X → Finset V) (x z : V) :=
  (starts r univ x).filter fun i => z ∉ r i ∧ i ∉ starts r univ z

theorem blocked_iff {i : X} : i ∈ blocked r x z ↔
    x ∉ r i ∧ (∃ j, r j = insert x (r i)) ∧ z ∉ r i ∧ ¬ ∃ j, r j = insert z (r i) := by
  by_cases a : z ∈ r i <;> simp [blocked,start_iff,a,and_assoc]

theorem doubles (b : Rows r w) (ne : z ≠ x) :
    (∑ i ∈ starts r univ x ∩ starts r univ z, w i) ≤ ∑ i ∈ hits r x z, w i := by
  let s := starts r univ x ∩ starts r univ z
  have ex : ∀ i : X, ∃ j, i ∈ s → r j = insert z (r i) := by
    intro i
    by_cases a : i ∈ s
    · obtain ⟨j,_,e⟩ := (start_iff.mp (mem_inter.mp a).2).2.2
      exact ⟨j,fun _ => e⟩
    exact ⟨i,fun h => False.elim (a h)⟩
  choose g e using ex
  apply sum_le_sum_of_injOn g
  · intro i hi j hj h
    have l : insert z (r i) = insert z (r j) := by rw [← e i hi,← e j hj,h]
    have k := congrArg (fun A : Finset V => A.erase z) l
    simp only [erase_insert (start_iff.mp (mem_inter.mp hi).2).2.1,
      erase_insert (start_iff.mp (mem_inter.mp hj).2).2.1] at k
    exact b.table.inj k
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨_,n,k,_,hk⟩ := start_iff.mp (mem_inter.mp hi).1
    obtain ⟨l,hl⟩ := b.table.join k (g i)
    refine mem_filter.mpr ⟨start_iff.mpr ⟨mem_univ _,?_,l,mem_univ _,?_⟩,?_⟩
    · rw [e i hi]
      simp [n,ne.symm]
    · rw [hl,hk,insert_union,union_eq_right.mpr (show r i ⊆ r (g i) from by
        rw [e i hi];exact subset_insert _ _)]
    rw [e i hi]
    exact mem_insert_self _ _
  · intro i hi
    apply b.mass.inc
    rw [e i hi]
    exact subset_insert _ _
  exact fun i _ _ => b.mass.pos i

theorem separate (r : X → Finset V) (w : X → ℝ) (x z : V) :
    (∑ i ∈ starts r univ x, w i) = (∑ i ∈ hits r x z, w i) +
      (∑ i ∈ starts r univ x ∩ starts r univ z, w i) + ∑ i ∈ blocked r x z, w i := by
  have e : starts r univ x ∩ starts r univ z =
      (starts r univ x).filter (fun i => i ∈ starts r univ z) := by ext; simp
  rw [hits,blocked,e,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ starts r univ z
  · simp [h,(start_iff.mp h).2.1]
  by_cases a : z ∈ r i <;> simp [h,a]

theorem blocked_bound (b : Least r w) (hx : x ∈ ground r) :
    ∃ z ∈ kept r x, size w - 2*freq r w z ≤ ∑ i ∈ blocked r x z, w i := by
  obtain ⟨z,hz,h⟩ := partner b hx
  rw [paired_eq b.rows,separate r w x z] at h
  exact ⟨z,hz,by linarith only [h,doubles b.rows (mem_erase.mp hz).1]⟩
end
end Frankl.Cube
