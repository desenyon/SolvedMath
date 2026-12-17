import ThreeTwins

/-! Internal edges of a subfamily in a list of coordinate directions.
These lemmas require distinct rows and do not use union closure. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] {r : X → Finset V} {x y : V} {s : Finset X}

def starts (r : X → Finset V) (s : Finset X) (y : V) :=
  s.filter fun i => y ∉ r i ∧ ∃ j ∈ s, r j = insert y (r i)

def edges (r : X → Finset V) (s : Finset X) (D : Finset V) :=
  ∑ y ∈ D, (starts r s y).card

def low (r : X → Finset V) (s : Finset X) (x : V) := s.filter fun i => x ∉ r i
def high (r : X → Finset V) (s : Finset X) (x : V) := s.filter fun i => x ∈ r i

theorem parts (r : X → Finset V) (s : Finset X) (x : V) :
    (low r s x).card + (high r s x).card = s.card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (fun i => x ∈ r i)

theorem start_iff {i : X} :
    i ∈ starts r s y ↔ i ∈ s ∧ y ∉ r i ∧ ∃ j ∈ s, r j = insert y (r i) := mem_filter

theorem slice (r : X → Finset V) (s : Finset X) (y : V) (p : X → Prop) [DecidablePred p]
    (h : ∀ i j, r j = insert y (r i) → (p i ↔ p j)) :
    starts r (s.filter p) y = (starts r s y).filter p := by
  ext i
  simp only [mem_filter,start_iff]
  constructor
  · rintro ⟨⟨e,d⟩,n,j,⟨m,_⟩,l⟩
    exact ⟨⟨e,n,j,m,l⟩,d⟩
  rintro ⟨⟨e,n,j,m,l⟩,d⟩
  exact ⟨⟨e,d⟩,n,j,⟨m,(h i j l).mp d⟩,l⟩

theorem split_dir (r : X → Finset V) (s : Finset X) (h : y ≠ x) :
    (starts r s y).card =
      (starts r (low r s x) y).card + (starts r (high r s x) y).card := by
  have d (i j) (e : r j = insert y (r i)) : x ∈ r i ↔ x ∈ r j := by simp [e,h.symm]
  rw [high,low,slice r s y (fun i => x ∈ r i) d,slice r s y (fun i => x ∉ r i) (fun i j e => not_congr (d i j e)),add_comm]
  exact (card_filter_add_card_filter_not (fun i => x ∈ r i)).symm

theorem split_edges (r : X → Finset V) (s : Finset X) {D : Finset V} (h : x ∉ D) :
    edges r s (insert x D) =
    edges r (low r s x) D + edges r (high r s x) D + (starts r s x).card := by
  unfold edges
  rw [sum_insert h,add_comm,← sum_add_distrib]
  exact congrArg (· + (starts r s x).card)
    (sum_congr rfl (fun y hy => split_dir _ _ (fun e => h (e ▸ hy))))

theorem cross (inj : Function.Injective r) (s : Finset X) (x : V) :
    (starts r s x).card ≤ min (low r s x).card (high r s x).card := by
  refine le_min (card_le_card fun i hi => mem_filter.mpr
    ⟨(start_iff.mp hi).1,(start_iff.mp hi).2.1⟩) ?_
  let f (i : X) := insert x (r i)
  have u : (starts r s x).image f ⊆ (high r s x).image r := by
    intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,g⟩ := (start_iff.mp hi).2.2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [g];simp⟩,g⟩
  have k : Set.InjOn f (starts r s x) := by
    intro i hi j hj e
    apply inj
    have a := congrArg (fun S : Finset V => S.erase x) e
    simpa only [f,erase_insert (start_iff.mp hi).2.1,erase_insert (start_iff.mp hj).2.1] using a
  rw [← card_image_of_injOn k]
  exact (card_le_card u).trans card_image_le
end
end Frankl.Cube
