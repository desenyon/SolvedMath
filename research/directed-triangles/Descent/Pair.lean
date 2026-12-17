import Descent.Separate

/-! Two distinct nonadjacent groups cannot both have a zero in one column.
Count the two disjoint successor sets and the predecessors of the first sender. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

omit [Fintype W] in
theorem bits_in {A : Finset W} (hs : A ⊆ S) : ∑ i ∈ S, bit A i = (A.card:ℤ) := by
  classical
  have he : S.filter (· ∈ A) = A := by ext; simp only [mem_filter,and_iff_right_iff_imp];exact fun x => hs x
  unfold bit
  rw [← sum_filter,he]
  simp

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem pair (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hx : 0 < Z i z) (hy : 0 < Z j z) : s i j ∨ s j i := by
  classical
  by_contra hn
  have hn' : j ∈ neutral s i := mem_neutral.mpr ⟨hne.symm,not_or.mp hn⟩
  have hp : 0 < P i z := by by_contra e;exact h.silent hi hj hn' hx hy e
  have hq : 0 < P j z := by by_contra e;exact h.silent hj hi (neutral_swap hn') hy hx e
  obtain ⟨u,hu,hpu,eu,hs⟩ := h.start_for hi hj hn' hx hy hp
  obtain ⟨v,hv,hpv,ev,ht⟩ := h.start_for hj hi (neutral_swap hn') hy hx hq
  have he := h.unique_start hu hv hx hi hpu hpv hs ht
  subst v
  rcases eu with rfl|eu <;> rcases ev with ev|ev
  · exact hne ev
  · exact hn (.inl ev)
  · exact hn (.inr (ev ▸ eu))
  exact h.wheel.separate hi hj hn' hu eu ev

theorem clique (z : V) (hi : i ∈ S) (hj : j ∈ S) (hx : 0 < P i z) (hy : 0 < P j z)
    (hne : i ≠ j) : s i j ∨ s j i := by
  obtain ⟨u,hu,huz⟩ := (h.sends).mp hx
  obtain ⟨v,hv,hvz⟩ := (h.sends).mp hy
  obtain ⟨w,hw,hw'⟩ := h.core.shared u (mem_part.mp hu).1 v (mem_part.mp hv).1 z huz hvz
  exact h.pair hi hj hne ((h.misses).mpr ⟨u,hu,hw⟩) ((h.misses).mpr ⟨v,hv,hw'⟩)

end Loads
end
end Triangle
