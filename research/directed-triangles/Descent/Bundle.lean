import Descent.Positive

/-! Uniform adjacency between distinct groups of rows. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}


open scoped Classical in
def part (g : V → W) (T : Finset V) (i : W) : Finset V := T.filter fun x => g x = i

omit [Fintype V] [Fintype W] in
@[simp] theorem mem_part : x ∈ part g T i ↔ x ∈ T ∧ g x = i := by
  classical
  simp only [part,mem_filter]

def slack (V : Type*) [Fintype V] (d : ℕ) : ℤ := 3*(d:ℤ) - Fintype.card V

structure ActiveCore (r : V → V → Prop) (d : ℕ) (T : Finset V) : Prop where
  hr : IsOriented r
  ht : ¬HasTriangle r
  size : Fintype.card V ≤ 3*d
  out : ∀ v, d ≤ (firstNeighbors r v).card
  rows : ∀ v ∈ T, Row r d v
  sq : Squares r T
  reach : ∀ v ∈ T, ∀ z ∈ neutral r v, ∃ u ∈ T, r v u ∧ r u z
  balanced : Balanced r T
  cover : ∀ v, ∃ u ∈ T, r u v
  shared : ∀ x ∈ T, ∀ y ∈ T, ∀ z, r x z → r y z →
    ∃ w, entry r x w = 0 ∧ entry r y w = 0

structure Projection (r : V → V → Prop) (d : ℕ) (T : Finset V)
    (g : V → W) (s : W → W → Prop) (S : Finset W) : Prop where
  core : ActiveCore r d T
  oriented : IsOriented s
  group : ∀ x ∈ T, g x ∈ S
  onto : ∀ i ∈ S, (part g T i).Nonempty
  cross : ∀ x ∈ T, ∀ y ∈ T, g x ≠ g y → (r x y ↔ s (g x) (g y))

omit [Fintype W] in
theorem cycle_labels (hr : IsOriented s) (ht : ¬HasTriangle s)
    {u v : W} (e : i = j ∨ s i j) (f : j = u ∨ s j u)
    (k : u = v ∨ s u v) (l : v = i ∨ s v i) :
    (i = j ∧ j = u ∧ u = v) ∨ (s i j ∧ s j u ∧ s u v ∧ s v i) := by
  have ha : ∀ a b, s a b → ¬s b a := fun _ _ => hr.asymmetric
  have hb : ∀ a b c, s a b → s b c → ¬s c a :=
    fun a b c ab bc ca => ht ⟨a,b,c,ab,bc,ca⟩
  grind only

namespace Projection
variable (h : Projection r d T g s S)
include h

omit [Fintype W] in
theorem up (hx : x ∈ T) (hy : y ∈ T) (e : r x y) : g x = g y ∨ s (g x) (g y) :=
  or_iff_not_imp_left.mpr fun ne => (h.cross x hx y hy ne).mp e

omit [Fintype W] in
theorem down (hx : x ∈ part g T i) (hy : y ∈ part g T j) (e : s i j) : r x y := by
  obtain ⟨hu,rfl⟩ := mem_part.mp hx
  obtain ⟨hv,rfl⟩ := mem_part.mp hy
  exact (h.cross x hu y hv (different h.oriented e)).mpr e

omit [Fintype W] in
theorem split (f : V → ℤ) : ∑ i ∈ S, ∑ x ∈ part g T i, f x = ∑ x ∈ T, f x := by
  classical
  simp only [part,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by simp [h.group x hx]

theorem between (hx : x ∈ part g T j) (hy : y ∈ part g T i) (hne : j ≠ i) :
    entry r x y = entry s j i := by
  obtain ⟨hu,rfl⟩ := mem_part.mp hx
  obtain ⟨hv,rfl⟩ := mem_part.mp hy
  have he : x ≠ y := fun e => hne (congrArg g e)
  have hf : y ∈ neutral r x ↔ g y ∈ neutral s (g x) := by
    rw [mem_neutral,mem_neutral,h.cross x hu y hv hne,h.cross y hv x hu hne.symm]
    exact ⟨fun h => ⟨hne.symm,h.2⟩,fun h => ⟨he.symm,h.2⟩⟩
  unfold entry mark blank
  have hg := h.cross x hu y hv hne
  split_ifs <;> grind only

theorem internal_columns (q : V → ℤ) (eq : ∀ v, ∑ u ∈ T, q u * entry r u v = 0)
    (hi : i ∈ S) (x : V) (hx : x ∈ part g T i) :
    ∑ u ∈ part g T i, q u * entry r u x =
      -∑ j ∈ S, (∑ u ∈ part g T j, q u) * entry s j i := by
  classical
  have e := eq x
  rw [← h.split,← add_sum_erase _ _ hi] at e
  rw [← add_sum_erase _ _ hi,entry_diag h.oriented,mul_zero,zero_add,eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ e
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [sum_mul]
  exact sum_congr rfl fun u hu => by rw [h.between hu hx (mem_erase.mp hj).1]

end Projection

structure Bundle (r : V → V → Prop) (d : ℕ) (T : Finset V)
    (g : V → W) (s : W → W → Prop) (S : Finset W) : Prop extends Projection r d T g s S where
  wheel : Wheel s S

end
end Triangle
