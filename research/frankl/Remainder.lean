import Sharp

/-! For deletion of one coordinate, take the heavier copy of each row.
The remaining weight lives on the traces occurring twice. -/
open Finset
namespace Frankl.Twins
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V}

abbrev P (r : X → Finset V) (x : V) := traceRow r (kept r x)
def Twin (r : X → Finset V) (x : V) (i : Views r x) : Prop :=
  Original r x i ∧ ∃ j, r j = insert x i.val
def bothRows (r : X → Finset V) (x : V) := univ.filter (Twin r x)
@[simp] theorem mem_both {i : Views r x} : i ∈ bothRows r x ↔ Twin r x i := by
  simp [bothRows]

def heavy (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) :=
  max (lowerAt r w x i) (upperAt r w x i)

theorem either_copy (i : Views r x) : Original r x i ∨ ∃ j, r j = insert x i.val := by
  obtain ⟨j,h⟩ := mem_traces.mp i.property
  rw [view] at h
  by_cases e : x ∈ r j
  · exact .inr ⟨j,by rw [← h,insert_erase e]⟩
  rw [erase_eq_of_notMem e] at h
  exact .inl ⟨j,h⟩

theorem heavy_mass (b : Rows r w) (x : V) : Mass (P r x) (heavy r w x) := by
  refine ⟨fun i => le_max_of_le_left (atRow_nonneg b.mass _),?_⟩
  intro i j h
  change i.val ⊆ j.val at h
  apply max_le _ ((upper_mono b h).trans (le_max_right _ _))
  rcases either_copy j with l|u
  · exact (b.increasing h l).trans (le_max_left _ _)
  exact (b.increasing (h.trans (subset_insert _ _)) u).trans (le_max_right _ _)

theorem cheap_pos (m : Mass r w) (i : Views r x) : 0 ≤ cheap r w x i :=
  le_min (atRow_nonneg m _) (atRow_nonneg m _)

theorem cheap_le (w : X → ℝ) (i : Views r x) : cheap r w x i ≤ heavy r w x i :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem cheap_zero (m : Mass r w) {i : Views r x} (h : ¬ Twin r x i) :
    cheap r w x i = 0 := by
  rcases original_or_zero m i with a|e
  · exact cheap_of_absent m i fun v => h ⟨a,v⟩
  exact le_antisymm ((min_le_left _ _).trans e.le) (cheap_pos m i)

theorem cheap_mono (b : Rows r w) {i j : Views r x} (h : i.val ⊆ j.val)
    (u : Twin r x j) : cheap r w x i ≤ cheap r w x j := by
  rw [b.cheap_of_upper j u.2]
  exact (min_le_left _ _).trans (b.increasing h u.1)

theorem split_mass (r : X → Finset V) (w : X → ℝ) (i : Views r x) :
    massAt r w x i = heavy r w x i + cheap r w x i := by
  rw [massAt,two_weights _ i.property,heavy,cheap,add_comm (max _ _),min_add_max]
  rfl

theorem split_score (r : X → Finset V) (w : X → ℝ) (hy : y ∈ kept r x) :
    score r w y = score (P r x) (heavy r w x) y + score (P r x) (cheap r w x) y := by
  rw [← push_score r w hy]
  change score (P r x) (massAt r w x) y = _
  simp only [score,split_mass,add_mul,sum_add_distrib]

theorem score_add (r : X → Finset V) (u v : X → ℝ) (y : V) :
    score r (u + v) y = score r u y + score r v y := by
  simp only [score,Pi.add_apply,add_mul,sum_add_distrib]

omit [DecidableEq V] [Fintype X] in
theorem mass_add {v : X → ℝ} (m : Mass r w) (n : Mass r v) : Mass r (w+v) :=
  ⟨fun i => add_nonneg (m.pos i) (n.pos i),fun _ _ h => add_le_add (m.inc h) (n.inc h)⟩
end
end Frankl.Twins
