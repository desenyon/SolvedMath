import Descent

/-! Use indicator weights. The variation term counts exactly the
one-element inclusions crossing into the chosen subfamily. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {s : Finset X} {x : V} {p : V → ℝ}

def mark (s : Finset X) (i : X) : ℝ := if i ∈ s then 1 else 0

def countIn (r : X → Finset V) (s : Finset X) (x : V) : ℝ :=
  (s.filter (fun i => x ∈ r i)).card

def crosses (r : X → Finset V) (s : Finset X) (x : V) (i : Views r x) : Prop :=
  Original r x i ∧ (∃ j ∈ s, r j = insert x i.val) ∧ ¬ ∃ j ∈ s, r j = i.val

def entries (r : X → Finset V) (s : Finset X) (x : V) : ℝ :=
  (univ.filter (crosses r s x)).card

omit [Fintype X] [DecidableEq V] in
theorem marked_mass (h : UpperRows r s) : Mass r (mark s) := by
  refine ⟨fun i => by unfold mark;split <;> norm_num,?_⟩
  intro i j ij
  by_cases z : i ∈ s
  · simp [mark,z,h z ij]
  simp [mark,z]
  split <;> norm_num

theorem mark_size (s : Finset X) : size (mark s) = s.card := by
  simp [size,mark]

theorem mark_freq (r : X → Finset V) (s : Finset X) :
    freq r (mark s) = countIn r s := by
  funext x
  rw [freq,countIn]
  have e : univ.filter (fun i => x ∈ r i ∧ i ∈ s) = s.filter (fun i => x ∈ r i) := by
    ext; simp [and_comm]
  rw [← e,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases z : x ∈ r i <;> simp [mark,z]

theorem Table.row_mark (t : Table r) (s : Finset X) (A : Finset V) :
    atRow r (mark s) A = if ∃ i ∈ s, r i = A then 1 else 0 := by
  split
  next h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [t.at_present,mark,ite_eq_left hj]
  next h =>
    apply sum_eq_zero
    intro i _
    by_cases a : r i = A
    · have n : i ∉ s := fun k => h ⟨i,k,a⟩
      simp [a,mark,n]
    simp [a]

theorem Table.count_entries (t : Table r) (s : Finset X) (x : V) :
    variation r (mark s) x = entries r s x := by
  unfold variation entries
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  unfold pairGap cheap upperAt lowerAt crosses
  rw [t.row_mark,t.row_mark]
  by_cases a : Original r x i <;>
    by_cases b : ∃ j ∈ s, r j = insert x i.val <;>
    by_cases c : ∃ j ∈ s, r j = i.val <;> norm_num [a,b,c]

theorem Anchored.upper (a : Anchored r x p) (t : Table r) (h : UpperRows r s) :
    3 * (s.card:ℝ) + entries r s x ≤ 7 * mean (ground r) p (countIn r s) := by
  have k := a.safe _ (marked_mass h)
  rwa [mark_size,t.count_entries,mark_freq] at k

theorem Everywhere.upper (a : Everywhere r p) (t : Table r) (h : UpperRows r s) :
    ((ground r).card:ℝ) * (3*(s.card:ℝ)) + (∑ x ∈ ground r, entries r s x) ≤
      7 * ((ground r).card:ℝ) * mean (ground r) p (countIn r s) := by
  have k := a.margin _ (marked_mass h)
  simp only [totalGap,t.count_entries,mark_size,mark_freq] at k
  exact k
end
end Frankl
