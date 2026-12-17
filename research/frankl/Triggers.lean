import Equality
/-! If equality holds, every choice yields a two-element cover of
the occurrences of a third coordinate. On a row containing both chosen
coordinates one can already find the second without the first. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ}
    {x y : V}

def Triggers (r : X → Finset V) (x y z : V) : Prop :=
  z ∈ (kept r x).erase y ∧ ∀ i, z ∈ r i → x ∈ r i ∨ y ∈ r i

theorem Boundary.third_set (b : Boundary r w) (h : ChoiceAt r w x y) :
    ((kept r x).erase y).Nonempty := by
  by_contra! e
  apply b.no_single (mem_erase.mp h.other).2
  obtain ⟨j,eq⟩ := b.coatom (b.minimal h.head)
  refine ⟨j,?_⟩
  rw [eq,← insert_erase h.other,e]
  rfl

theorem Boundary.trigger (b : Boundary r w) (h : ChoiceAt r w x y) :
    ∃ z, Triggers r x y z := by
  by_contra no
  have d (z) (hz : z ∈ (kept r x).erase y) :
      ∃ i, z ∈ r i ∧ r i ⊆ (kept r x).erase y := by
    by_contra! bad
    apply no
    refine ⟨z,hz,fun i hi => ?_⟩
    by_contra! m
    exact bad i hi (fun v e => mem_erase.mpr ⟨by rintro rfl;exact m.2 e,
      mem_erase.mpr ⟨by rintro rfl;exact m.1 e,row_sub r i e⟩⟩)
  let L := univ.filter (fun i => r i ⊆ (kept r x).erase y)
  obtain ⟨z,hz⟩ := b.third_set h
  obtain ⟨a,_,s⟩ := d z hz
  obtain ⟨j,hj,top⟩ := exists_max_image L (fun i => (r i).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have jsub := (mem_filter.mp hj).2
  apply b.no_double h
  refine ⟨j,Subset.antisymm jsub ?_⟩
  intro v hv
  obtain ⟨i,hi,isub⟩ := d v hv
  obtain ⟨k,e⟩ := b.table.join j i
  have hk : k ∈ L := mem_filter.mpr ⟨mem_univ _,by rw [e];exact union_subset jsub isub⟩
  have eq := eq_of_subset_of_card_le (show r j ⊆ r k by rw [e];exact subset_union_left)
    (top k hk)
  rw [eq,e]
  exact mem_union_right _ hi

theorem Boundary.inside (b : Boundary r w) (h : ChoiceAt r w x y)
    (a : X) (ha : 0 < w a) (xa : x ∈ r a) (ya : y ∈ r a) :
    ∃ i, y ∈ r i ∧ x ∉ r i ∧ r i ⊆ r a := by
  let j : Views r x := ⟨(r a).erase x,mem_traces.mpr ⟨a,view r x a⟩⟩
  have hitj : y ∈ j.val := mem_erase.mpr ⟨(mem_erase.mp h.other).1,ya⟩
  have sub : j.val ⊆ r a := erase_subset _ _
  by_cases g : Original r x j
  · obtain ⟨i,e⟩ := g
    exact ⟨i,by rw [e];exact hitj,by rw [e];exact missing j.property,by rw [e];exact sub⟩
  have high : 0 < price r w x y j := by
    have eq : insert x j.val = r a := insert_erase xa
    simpa [price,g,hitj,upperAt,eq,b.table.at_present] using ha
  have m := b.used h high
  rw [needs,ite_eq_left hitj] at m
  obtain ⟨l,ll,yl,e⟩ := m
  obtain ⟨i,eq⟩ := present (b.rows.pair_of_drop l.property j.property ll e).base
  exact ⟨i,by rw [eq];exact yl,by rw [eq];exact missing l.property,by rw [eq];exact ll.trans sub⟩
end
end Frankl
