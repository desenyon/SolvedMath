import Flat

/-! Keep the positive nonempty rows and put their minimum weight
on the empty row. This also handles tables padded with zero rows. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {d : ℝ}

def RealRow (r : X → Finset V) (w : X → ℝ) (i : X) : Prop :=
  r i ≠ ∅ ∧ 0 < w i

abbrev Core (r : X → Finset V) (w : X → ℝ) := { i // RealRow r w i }

def padded (r : X → Finset V) (w : X → ℝ) : Option (Core r w) → Finset V
  | none => ∅
  | some i => r i.val

def padMass (r : X → Finset V) (w : X → ℝ) (d : ℝ) : Option (Core r w) → ℝ
  | none => d
  | some i => w i.val

structure Bottom (r : X → Finset V) (w : X → ℝ) (d : ℝ) : Prop where
  attained : ∃ i, RealRow r w i ∧ w i = d
  least : ∀ i, RealRow r w i → d ≤ w i

omit [DecidableEq V] [Fintype X] in
theorem Bottom.pos (h : Bottom r w d) : 0 < d := by
  obtain ⟨i,m,rfl⟩ := h.attained
  exact m.2

theorem Rows.bottom (b : Rows r w) (h : 0 < atRow r w (ground r)) :
    ∃ d, Bottom r w d := by
  obtain ⟨i,e⟩ := b.table.top
  rw [← e,b.table.at_present] at h
  have a : RealRow r w i := ⟨by rw [e];exact b.table.has_ground.ne_empty,h⟩
  let L := univ.filter (RealRow r w)
  obtain ⟨k,hk,m⟩ := exists_min_image L w ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  exact ⟨w k,⟨k,(mem_filter.mp hk).2,rfl⟩,fun j hj => m j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

omit [Fintype X] in
theorem Rows.pad_table (b : Rows r w) (h : Bottom r w d) :
    Table (padded r w) := by
  constructor
  · rintro (_|i) (_|j) eq
    · rfl
    · exact False.elim (j.property.1 eq.symm)
    · exact False.elim (i.property.1 eq)
    exact congrArg some (Subtype.ext (b.table.inj eq))
  · rintro (_|i) (_|j)
    · exact ⟨none,by simp [padded]⟩
    · exact ⟨some j,by simp [padded]⟩
    · exact ⟨some i,by simp [padded]⟩
    obtain ⟨k,e⟩ := b.table.join i.val j.val
    have ik : r i.val ⊆ r k := by rw [e];exact subset_union_left
    have ne : r k ≠ ∅ := (nonempty_of_ne_empty i.property.1).mono ik |>.ne_empty
    exact ⟨some ⟨k,ne,i.property.2.trans_le (b.mass.inc ik)⟩,e⟩
  obtain ⟨i,hi,_⟩ := h.attained
  obtain ⟨y,hy⟩ := nonempty_of_ne_empty hi.1
  exact ⟨some ⟨i,hi⟩,y,hy⟩

omit [Fintype X] in
theorem Rows.pad_mass (b : Rows r w) (h : Bottom r w d) :
    Mass (padded r w) (padMass r w d) := by
  constructor
  · rintro (_|i)
    · exact h.pos.le
    exact b.mass.pos _
  rintro (_|i) (_|j) ij
  · exact le_rfl
  · exact h.least _ j.property
  · exact False.elim (i.property.1 (Subset.antisymm ij (empty_subset _)))
  exact b.mass.inc ij

theorem pad_sub (r : X → Finset V) (w : X → ℝ) :
    ground (padded r w) ⊆ ground r := by
  intro y hy
  obtain ⟨_|i,_,hi⟩ := mem_biUnion.mp hy
  · exact False.elim (notMem_empty y hi)
  exact row_sub r i.val hi

theorem pad_freq (h : Mass r w) (d : ℝ) (x : V) :
    freq (padded r w) (padMass r w d) x = freq r w x := by
  rw [freq,Fintype.sum_option]
  simp only [padded,notMem_empty,ite_false,zero_add,padMass]
  let f (i : X) := if x ∈ r i then w i else 0
  change (∑ i : Core r w, f i.val) = ∑ i, f i
  rw [← sum_subtype (p := RealRow r w) (univ.filter (RealRow r w)) (by simp) f]
  apply sum_filter_of_ne
  intro i _ e
  by_cases k : x ∈ r i
  · have z : w i ≠ 0 := by simpa [f,k] using e
    exact ⟨(show (r i).Nonempty from ⟨x,k⟩).ne_empty,(h.pos i).lt_of_ne z.symm⟩
  exact False.elim (e (by simp [f,k]))

theorem pad_size (h : Mass r w) (d : ℝ) :
    size (padMass r w d) = size w + d - atRow r w ∅ := by
  rw [size,Fintype.sum_option]
  let f (i : X) := w i - if r i = ∅ then w i else 0
  have s : (∑ i : Core r w, w i.val) = ∑ i, f i := by
    have e : (∑ i : Core r w, w i.val) = ∑ i : Core r w, f i.val := by
      apply sum_congr rfl
      intro i _
      simp [f,i.property.1]
    rw [e,← sum_subtype (p := RealRow r w) (univ.filter (RealRow r w)) (by simp) f]
    apply sum_filter_of_ne
    intro i _ a
    have n : r i ≠ ∅ := by intro k;exact a (by simp [f,k])
    have t : w i ≠ 0 := by simpa [f,n] using a
    exact ⟨n,(h.pos i).lt_of_ne t.symm⟩
  simp only [padMass]
  rw [s]
  unfold f size atRow
  rw [sum_sub_distrib]
  ring
end
end Frankl
