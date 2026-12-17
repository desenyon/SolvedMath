import Accounting
/-! The full row and the row just below it at a least frequent
coordinate. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V}

def Lowest (r : X → Finset V) (w : X → ℝ) (x : V) : Prop :=
  x ∈ ground r ∧ ∀ y ∈ ground r, freq r w x ≤ freq r w y

theorem Table.lowest (t : Table r) (w : X → ℝ) : ∃ x, Lowest r w x :=
  exists_min_image (ground r) _ t.has_ground

theorem Table.top (t : Table r) : ∃ i, r i = ground r := by
  obtain ⟨i,_,_⟩ := t.live
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun k => (r k).card) ⟨i,mem_univ _⟩
  refine ⟨j,Subset.antisymm (row_sub r j) ?_⟩
  intro y hy
  obtain ⟨k,_,g⟩ := mem_biUnion.mp hy
  obtain ⟨l,e⟩ := t.join j k
  have eq := eq_of_subset_of_card_le (show r j ⊆ r l from by rw [e];exact subset_union_left)
    (h l (mem_univ l))
  rw [eq,e]
  exact mem_union_right _ g

theorem Least.twins (b : Least r w) (hx : x ∈ ground r) :
    ∃ i j, x ∉ r i ∧ r j = insert x (r i) ∧ 0 < w i ∧ 0 < w j := by
  obtain ⟨⟨q,hq⟩,h⟩ := b.one_drop hx
  obtain ⟨A,B,_,d,sub,_,_,k⟩ := h q hq
  obtain ⟨i,hi⟩ := present k.base
  obtain ⟨j,hj⟩ := present k.twin
  have pi := k.base
  have pj := k.twin
  rw [← hi,b.table.at_present] at pi
  rw [← hj,b.table.at_present] at pj
  exact ⟨i,j,by rw [hi];exact fun e => d (sub.1 e),by rw [hi,hj],pi,pj⟩

theorem Least.top_positive (b : Least r w) : 0 < atRow r w (ground r) := by
  obtain ⟨x,h⟩ := b.table.has_ground
  obtain ⟨i,_,_,_,d,_⟩ := b.twins h
  have e := b.increasing (row_sub r i) b.table.top
  rw [b.table.at_present] at e
  exact d.trans_le e

theorem Least.outside (b : Least r w) (l : Lowest r w x)
    {y} (hy : y ∈ kept r x) : ∃ i, x ∉ r i ∧ y ∈ r i := by
  obtain ⟨ne,h⟩ := mem_erase.mp hy
  by_contra! hn
  have imp (i) (e : y ∈ r i) : x ∈ r i := by
    by_contra d
    exact hn i d e
  obtain ⟨i,j,dx,eq,_,pos⟩ := b.twins l.1
  apply (l.2 y h).not_gt
  apply sum_lt_sum
  · intro k _
    by_cases e : y ∈ r k
    · simp [e,imp k e]
    simp only [e,ite_eq_right,not_false_eq_true]
    split
    · exact b.mass.pos _
    exact le_rfl
  have dy : y ∉ r j := by
    rw [eq]
    exact fun e => dx (imp i ((mem_insert.mp e).resolve_left ne))
  have xj : x ∈ r j := by rw [eq];simp
  exact ⟨j,mem_univ _,by simpa [dy,xj]⟩

theorem Least.coatom (b : Least r w) (l : Lowest r w x) :
    ∃ i, r i = kept r x := by
  let N := univ.filter (fun i => x ∉ r i)
  obtain ⟨z,hz⟩ := b.still_live l.1
  obtain ⟨a,d,_⟩ := b.outside l hz
  obtain ⟨j,hj,h⟩ := exists_max_image N (fun i => (r i).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have nj : x ∉ r j := (mem_filter.mp hj).2
  refine ⟨j,Subset.antisymm (fun y hy => mem_erase.mpr
    ⟨by rintro rfl; exact nj hy,row_sub r j hy⟩) ?_⟩
  intro y hy
  obtain ⟨k,nk,g⟩ := b.outside l hy
  obtain ⟨i,e⟩ := b.table.join j k
  have ni : i ∈ N := mem_filter.mpr ⟨mem_univ _,by simp [e,nj,nk]⟩
  have eq := eq_of_subset_of_card_le (show r j ⊆ r i from by rw [e];exact subset_union_left)
    (h i ni)
  rw [eq,e]
  exact mem_union_right _ g
end
end Frankl
