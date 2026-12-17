import Saturation
/-! The same two-element cover can be required to have a sparse pair
and a dense pair. Membership implications hold even for rows of weight zero. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y z : V} {p : V → ℝ}

theorem Boundary.covers (b : Boundary r w) (h : ChoiceAt r w x y)
    (d : 7 * joint r w x y ≤ size w)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (pos : 0 < p z) :
    ∀ j, z ∈ r j → x ∈ r j ∨ y ∈ r j := by
  obtain ⟨i,ny,u⟩ := b.payable h d
  obtain ⟨a,ha⟩ := i.property
  obtain ⟨k,hk⟩ := present u
  have pk := u
  unfold upperAt at pk
  rw [← hk,b.table.at_present] at pk
  intro j hj
  by_contra! bad
  obtain ⟨l,el⟩ := b.table.join a j
  obtain ⟨n,en⟩ := b.table.join k j
  have xl : x ∉ r l := by rw [el,ha];simp [missing i.val.property,bad.1]
  have yl : y ∉ r l := by rw [el,ha];simp [ny,bad.2]
  have eq : r n = insert x (r l) := by rw [en,hk,el,ha,insert_union]
  have kn : r k ⊆ r n := by rw [en];exact subset_union_left
  let t : Views r x := ⟨r l,mem_traces.mpr ⟨l,by rw [view,erase_eq_of_notMem xl]⟩⟩
  have orig : Original r x t := ⟨l,rfl⟩
  have pt : 0 < upperAt r w x t := by
    change 0 < atRow r w (insert x (r l))
    rw [← eq,b.table.at_present]
    exact pk.trans_le (b.mass.inc kn)
  apply b.missed h c hz pos orig yl pt
  change z ∈ r l
  rw [el]
  exact mem_union_right _ hj

theorem Boundary.triple (b : Boundary r w) (hx : x ∈ ground r) :
    ∃ y z, ChoiceAt r w x y ∧ 7 * joint r w x y ≤ size w ∧
      3 * size w ≤ 14 * joint r w x z ∧ Triggers r x y z := by
  obtain ⟨y,h,d⟩ := b.sparse hx
  obtain ⟨p,c,z,hz,pos,big⟩ := b.direction hx
  have l : 3 * size w ≤ 14 * joint r w x z := by linarith only [b.regular hx,big]
  refine ⟨y,z,h,d,l,⟨mem_erase.mpr ⟨?_,hz⟩,b.covers h d c hz pos⟩⟩
  rintro rfl
  obtain ⟨a,e⟩ := b.table.top
  have t := b.top_positive
  rw [← e,b.table.at_present] at t
  have wp : 0 < size w := t.trans_le (single_le_sum (s := univ) (f := w)
    (fun i _ => b.mass.pos i) (mem_univ a))
  linarith only [d,l,wp]
end
end Frankl
