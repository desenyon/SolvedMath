import Descent.Inverse

/-! Locate a column by the last possible group of senders.
Only the terminal group can contribute a partial set of zeros. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

structure Slot (r : V → V → Prop) (g : V → W) (T : Finset V)
    (s : W → W → Prop) (S : Finset W) (q : V → ℤ) (Q : ℤ) (z : V) (t : W) : Prop where
  mem : t ∈ S
  head : ∃ a, First s (leftRows s S t) a ∧ 0 < amount q (mark r) g T a z
  stop : ∀ i ∈ S, s t i → ¬0 < amount q (mark r) g T i z
  after : ∀ i ∈ rightRows s S t, amount q (miss r) g T i z = Q
  far : ∀ i ∈ absent s S t, amount q (miss r) g T i z = 0
  before : ∀ i ∈ leftRows s S t, amount q (miss r) g T i z = 0

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem slot (z : V) : ∃ t, Slot r g T s S q Q z t := by
  classical
  let D := S.filter fun u => 0 < P u z
  have hc : CompleteOn s D := by
    intro i hi j hj
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,hq⟩ := mem_filter.mp hj
    exact h.clique z hi hj hp hq
  obtain ⟨w,hw,e⟩ := h.some_sender z
  obtain ⟨a,hf⟩ := hc.source h.wheel.hr h.wheel.ht ⟨w,mem_filter.mpr ⟨hw,e⟩⟩
  obtain ⟨ha,hp⟩ := mem_filter.mp hf.1
  obtain ⟨t,ht,hat⟩ := h.wheel.back ha
  have stop (u) (hu : u ∈ S) (e : s u a) : ¬0 < P u z := fun k =>
    h.wheel.hr.asymmetric e (hf.2 u (mem_filter.mpr ⟨hu,k⟩) (different h.wheel.hr e))
  have loc (u) (hu : u ∈ S) (k : 0 < P u z) : u = t ∨ s u t := by
    by_cases he : u = a
    · exact .inr (he.symm ▸ (mem_left.mp hat.1).2)
    have hm : u ∈ rightRows s S a := mem_right.mpr
      ⟨hu,hf.2 u (mem_filter.mpr ⟨hu,k⟩) he⟩
    rw [h.wheel.exchange ht hat] at hm
    exact (mem_insert.mp hm).imp_right fun hh => (mem_left.mp (mem_erase.mp hh).2).2
  have far (u) (hu : u ∈ absent s S t) : N u z = Q := by
    rw [← h.wheel.first_shift ht hat] at hu
    exact h.full_before hp stop hu
  have off (u) (hu : u ∈ S) (etu : s t u) : ¬0 < P u z := by
    intro k
    exact (loc u hu k).elim (different h.wheel.hr etu).symm (h.wheel.hr.asymmetric etu)
  refine ⟨t,ht,⟨a,hat,hp⟩,off,?_,?_,?_⟩
  · intro i hi
    obtain ⟨his,eti⟩ := mem_right.mp hi
    apply h.empty his (off i his eti)
    intro j hj eij hjp
    rcases loc j hj hjp with rfl|ejt
    · exact h.wheel.hr.asymmetric eti eij
    exact h.wheel.ht ⟨t,i,j,eti,eij,ejt⟩
  · intro i hi
    have := far i hi
    have := h.limits (mem_absent.mp hi).1 z
    omega
  intro i hi
  obtain ⟨his,eit⟩ := mem_left.mp hi
  have := h.limits his z
  by_contra he
  have pt := h.prevent eit (show 0 < Z i z by omega)
  have lower (u) (hu : u ∈ S) : Q * bit (absent s S t) u ≤ N u z := by
    by_cases hs : u ∈ absent s S t
    · simp [bit,hs,far u hs]
    simpa [bit,hs] using (h.limits hu z).2.1
  have upper (u) (hu : u ∈ S) : P u z ≤ Q * bit (leftRows s S t) u := by
    by_cases hs : u ∈ leftRows s S t
    · rw [show bit (leftRows s S t) u = 1 by simp [bit,hs],mul_one]
      have := h.limits hu z
      omega
    have hn : ¬0 < P u z := fun hk => (loc u hu hk).elim
      (fun eq => pt (eq ▸ hk)) (fun e => hs (mem_left.mpr ⟨hu,e⟩))
    simpa [bit,hs] using le_of_not_gt hn
  have low := sum_le_sum lower
  have le := sum_le_sum upper
  have e₁ : absent s S t ⊆ S := fun _ hu => (mem_absent.mp hu).1
  have e₂ : leftRows s S t ⊆ S := fun _ hu => (mem_left.mp hu).1
  have eql : ∑ u ∈ S, P u z = ∑ u ∈ S, Q * bit (leftRows s S t) u := by
    apply le_antisymm le
    rw [h.balance z,← mul_sum,bits_in e₂,h.wheel.regular ht]
    rw [← mul_sum,bits_in e₁,h.wheel.equal_parts ht] at low
    exact low
  have hi' := (sum_eq_sum_iff_of_le upper).mp eql i his
  rw [show bit (leftRows s S t) i = 1 by simp [bit,hi],mul_one] at hi'
  omega

end Loads
end
end Triangle
