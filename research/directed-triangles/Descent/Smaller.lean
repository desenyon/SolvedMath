import Descent.Capacity

/-! A grouped square core yields a proper induced set attaining the
original one-third outdegree threshold. No indegree conclusion is needed. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

def Dense (r : V → V → Prop) (X : Finset V) :=
  ∀ x ∈ X, X.card ≤ 3 * (rightRows r X x).card

def Smaller (r : V → V → Prop) :=
  ∃ X : Finset V, X.Nonempty ∧ X ≠ univ ∧ Dense r X

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem smaller : Smaller r := by
  classical
  choose f hf using h.slot
  obtain ⟨t,ht,B,_,hc,le,lt⟩ := h.peak hf
  let G := part f univ t
  let X := G.filter fun x => Z t x < Q
  let Y := pool f (rightRows s S t)
  have info (x) (hx : x ∈ X) : Slot r g T s S q Q x t ∧ Z t x < Q := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have k := hf x
    rw [(mem_part.mp hx).2] at k
    exact ⟨k,he⟩
  have hn : X.Nonempty := by
    by_contra no
    have e (x) (hx : x ∈ G) : Z t x = Q := by
      have nn : ¬Z t x < Q := fun hl => no ⟨x,mem_filter.mpr ⟨hx,hl⟩⟩
      have := h.limits ht x
      omega
    have he : allowance s S f d t - slack V d = G.card := by
      apply mul_left_cancel₀ h.positive.ne'
      rw [← (h.priced hf ht).1,bill,sum_congr rfl e,sum_const,nsmul_eq_mul,mul_comm]
    exact lt.ne he
  have proper : X ≠ univ := by
    obtain ⟨i,hi,eit⟩ := h.wheel.cover t ht
    obtain ⟨x,hx⟩ := h.onto i hi
    intro eq
    have hxx : x ∈ X := eq.symm ▸ mem_univ x
    obtain ⟨hs,hl⟩ := info x hxx
    obtain ⟨u,hu,eux⟩ := (h.sends).mp (h.terminal hs hl)
    exact h.core.hr.asymmetric (h.down hx hu eit) eux
  refine ⟨X,hn,proper,?_⟩
  intro x hx
  obtain ⟨hs,hl⟩ := info x hx
  have sub : firstNeighbors r x ⊆ Y ∪ rightRows r X x := by
    intro w hw
    have e := mem_firstNeighbors.mp hw
    rcases h.target hs hl e (hf w) with etw|⟨ew,hw'⟩
    · exact mem_union.mpr (.inl (mem_pool.mpr (mem_right.mpr ⟨(hf w).mem,etw⟩)))
    have hwx : w ∈ X := mem_filter.mpr ⟨mem_part.mpr ⟨mem_univ _,ew⟩,hw'⟩
    exact mem_union.mpr (.inr (mem_right.mpr ⟨hwx,e⟩))
  have hdeg := (h.core.out x).trans ((card_le_card sub).trans (card_union_le _ _))
  have hsz : X.card ≤ G.card := card_le_card (filter_subset _ _)
  change B + (Y.card:ℤ) = d at hc
  change (G.card:ℤ) ≤ 3*B at le
  omega

end Loads
end
end Triangle
