module
public import N.Blue
public import N.Attain

@[expose] public section
noncomputable section
namespace Lift

def covers {A : Type} (M N : Matroid A) (k : ℕ) : Prop :=
  ∃ U : Fin k → Set A, (∀ i, M.Indep (U i) ∧ N.Indep (U i)) ∧ ∀ x, ∃ i, x ∈ U i

theorem no_two : ¬covers (mat false) (mat true) 2 := by
  rintro ⟨U,h,g⟩
  have a (i : Fin 2) (m : Bool) : (mat m).Indep (U i) := by
    cases m
    · exact (h i).1
    exact (h i).2
  apply no_pair (a 0) (a 1)
  intro x
  obtain ⟨i,u⟩ := g x
  fin_cases i
  · exact Or.inl u
  exact Or.inr u

theorem integral :
    IsLeast {k | covers (mat false) (mat true) k} 3 := by
  constructor
  · obtain ⟨U,h,g⟩ := triple
    exact ⟨U,fun i => ⟨h i false,h i true⟩,g⟩
  rintro k ⟨U,h,g⟩
  by_contra! v
  apply no_two
  let W : Fin 2 → Set E := fun j => if u : j.val < k then U ⟨j.val,u⟩ else ∅
  refine ⟨W,?_,?_⟩
  · intro j
    unfold W
    split
    · exact h _
    exact ⟨(mat false).empty_indep,(mat true).empty_indep⟩
  intro x
  obtain ⟨i,a⟩ := g x
  exact ⟨⟨i.val,by omega⟩,by simpa [W] using a⟩

theorem fractional : IsLeast
    {r : ℝ | ∃ f, valid (mat false) (mat true) f ∧ (∑ S, f S) = r} (13 / 7) :=
  ⟨⟨w,feasible,sum_w⟩,by rintro r ⟨f,h,rfl⟩; exact necessary f h⟩
