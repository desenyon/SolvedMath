import Descent.Amounts

/-! A sender excludes zeros in predecessor groups. A positive neutral
contribution requires a sender nearby by two-step reachability. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem prevent (e : s i j) (hz : 0 < Z i z) : ¬0 < P j z := by
  obtain ⟨u,hu,hu0⟩ := (h.misses).mp hz
  intro hp
  obtain ⟨v,hv,hvz⟩ := (h.sends).mp hp
  exact zero_prevents h.core.hr h.core.ht (h.down hu hv e) hu0 hvz

theorem through (e : r z w) (hp : 0 < P i z) : Z i w < Q := by
  obtain ⟨v,hv,hvz⟩ := (h.sends).mp hp
  have hi := h.group v (mem_part.mp hv).1
  rw [(mem_part.mp hv).2] at hi
  have := h.limits hi w
  rcases two_steps h.core.hr h.core.ht hvz e with hvw|hvw
  · have hpos : 0 < P i w := (h.sends).mpr ⟨v,hv,hvw⟩
    omega
  have hn : 0 < N i w := (h.vacant).mpr ⟨v,hv,hvw⟩
  omega

theorem next (hn : 0 < N i z) (off : ¬0 < P i z) : ∃ j ∈ S, s i j ∧ 0 < P j z := by
  obtain ⟨v,hv,hvz⟩ := (h.vacant).mp hn
  obtain ⟨hvt,hvi⟩ := mem_part.mp hv
  obtain ⟨u,hu,evu,euz⟩ := h.core.reach v hvt z hvz
  refine ⟨g u,h.group u hu,?_,(h.sends).mpr ⟨u,mem_part.mpr ⟨hu,rfl⟩,euz⟩⟩
  rw [← hvi]
  exact (h.up hvt hu evu).resolve_left fun eq =>
    off ((h.sends).mpr ⟨u,mem_part.mpr ⟨hu,eq.symm.trans hvi⟩,euz⟩)

theorem empty (hi : i ∈ S) (off : ¬0 < P i z)
    (stop : ∀ j ∈ S, s i j → ¬0 < P j z) : Z i z = Q := by
  have hn : ¬0 < N i z := by
    intro hn
    obtain ⟨j,hj,e,hp⟩ := h.next hn off
    exact stop j hj e hp
  have := h.limits hi z
  omega

theorem some_sender (z : V) : ∃ i ∈ S, 0 < P i z := by
  obtain ⟨u,hu,e⟩ := h.core.cover z
  exact ⟨g u,h.group u hu,(h.sends).mpr ⟨u,mem_part.mpr ⟨hu,rfl⟩,e⟩⟩

end Loads
end
end Triangle
