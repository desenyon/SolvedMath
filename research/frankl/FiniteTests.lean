import Linear

/-! Equivalence of the real weight guarantee with a finite set of
linear inequalities indexed by upper subfamilies. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {p : V → ℝ} {x : V}

def TestAll (r : X → Finset V) (p : V → ℝ) : Prop :=
  ∀ s, UpperRows r s →
    ((ground r).card:ℝ) * (3*(s.card:ℝ)) + (∑ x ∈ ground r, entries r s x) ≤
      7 * ((ground r).card:ℝ) * mean (ground r) p (countIn r s)

def TestOne (r : X → Finset V) (x : V) (p : V → ℝ) : Prop :=
  ∀ s, UpperRows r s →
    3 * (s.card:ℝ) + entries r s x ≤ 7 * mean (ground r) p (countIn r s)

theorem Table.everywhere_iff (t : Table r) :
    Everywhere r p ↔ Law r p ∧ (∀ x ∈ ground r, 1 ≤ 7 * ((ground r).card:ℝ) * p x) ∧
        TestAll r p := by
  refine ⟨fun a => ⟨a.toLaw,a.floor,fun _ => a.upper t⟩,?_⟩
  rintro ⟨l,f,h⟩
  refine ⟨l,f,by_layers (fun u => ((ground r).card:ℝ) * (3*size u) + totalGap r u ≤
    7 * ((ground r).card:ℝ) * mean (ground r) p (freq r u)) ?_ ?_⟩
  · intro s hs
    simp only [mark_size,totalGap,t.count_entries,mark_freq]
    exact h s hs
  intro u v d a b k hu hv
  rw [layer_size,t.layer_total a b k,layer_mean]
  linarith only [hu,mul_le_mul_of_nonneg_left hv k]

theorem Table.anchored_iff (t : Table r) :
    Anchored r x p ↔ Law r p ∧ 1 ≤ 7*p x ∧ TestOne r x p := by
  refine ⟨fun a => ⟨a.toLaw,a.atom,fun _ => a.upper t⟩,?_⟩
  rintro ⟨l,f,h⟩
  refine ⟨l,f,by_layers (fun u => 3*size u + variation r u x ≤
      7*mean (ground r) p (freq r u)) ?_ ?_⟩
  · intro s hs
    rw [mark_size,t.count_entries,mark_freq]
    exact h s hs
  intro u v d a b k hu hv
  rw [layer_size,t.layer_variation a b k,layer_mean]
  linarith only [hu,mul_le_mul_of_nonneg_left hv k]

theorem Table.finite_descent (t : Table r)
    (bad : ∀ p, Law r p → (∀ x ∈ ground r, 1 ≤ 7*((ground r).card:ℝ)*p x) → ¬TestAll r p) :
    ∃ m < (ground r).card, Defeat V m := by
  apply t.descent
  rintro ⟨p,a⟩
  exact bad p a.toLaw a.floor ((t.everywhere_iff.mp a).2.2)
end
end Frankl
