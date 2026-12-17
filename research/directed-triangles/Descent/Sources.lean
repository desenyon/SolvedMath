import Descent.Start

/-! Two nonadjacent groups with zeros cannot share a predecessor.
If both send, each side has a first sender with no incoming arc from any sender. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

theorem Wheel.separate (k : Wheel s S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : j ∈ neutral s i) (ha : a ∈ S) (ei : s a i) (ej : s a j) : False := by
  obtain ⟨hne,e,f⟩ := mem_neutral.mp hn
  exact (k.after a ha i (mem_right.mpr ⟨hi,ei⟩) j
    (mem_right.mpr ⟨hj,ej⟩) hne.symm).elim e f

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem start_for (hi : i ∈ S) (hj : j ∈ S) (hn : j ∈ neutral s i)
    (hx : 0 < Z i z) (hy : 0 < Z j z) (hp : 0 < P i z) :
    ∃ a ∈ S, 0 < P a z ∧ (a = i ∨ s a i) ∧ ∀ u ∈ S, s u a → ¬0 < P u z := by
  classical
  let A := S.filter fun a => 0 < P a z ∧ (a = i ∨ s a i)
  have hc : CompleteOn s A := by
    intro a ha b hb ne
    obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,_,eb⟩ := mem_filter.mp hb
    rcases ea with rfl|ea
    · exact .inr (eb.resolve_left ne.symm)
    rcases eb with rfl|eb
    · exact .inl ea
    exact h.wheel.before i hi a (mem_left.mpr ⟨ha,ea⟩) b (mem_left.mpr ⟨hb,eb⟩) ne
  obtain ⟨a,ha⟩ := hc.source h.wheel.hr h.wheel.ht
    ⟨i,mem_filter.mpr ⟨hi,hp,.inl rfl⟩⟩
  obtain ⟨has,hpa,eai⟩ := mem_filter.mp ha.1
  refine ⟨a,has,hpa,eai,?_⟩
  intro u hu eua hpu
  have out : ¬(u = i ∨ s u i) := fun he => h.wheel.hr.asymmetric eua
    (ha.2 u (mem_filter.mpr ⟨hu,hpu,he⟩) (different h.wheel.hr eua))
  obtain ⟨ne,en⟩ := not_or.mp out
  have eai' := eai.resolve_left (fun e => en (e ▸ eua))
  have hni : i ∈ neutral s u := mem_neutral.mpr
    ⟨Ne.symm ne,en,fun e => h.prevent e hx hpu⟩
  have nu : u ≠ j := by rintro rfl;exact h.prevent eua hy hpa
  obtain ⟨p,ht⟩ := h.wheel.source hi
  have hc' : CompleteOn s (absent s S i) := by
    rw [← h.wheel.first_shift hi ht]
    exact h.wheel.before p (mem_left.mp ht.1).1
  have euj := (hc' u (mem_absent.mpr ⟨hu,hni⟩) j
    (mem_absent.mpr ⟨hj,neutral_swap hn⟩) nu).resolve_right (fun e => h.prevent e hy hpu)
  have naj : a ≠ j := by rintro rfl;exact (mem_neutral.mp hn).2.2 eai'
  have eaj := (h.wheel.after u hu a (mem_right.mpr ⟨has,eua⟩)
    j (mem_right.mpr ⟨hj,euj⟩) naj).resolve_right (fun e => h.prevent e hy hpa)
  exact h.wheel.separate hi hj hn has eai' eaj

theorem before_bound (ha : a ∈ S) (hp : 0 < P a z)
    (hs : ∀ u ∈ S, s u a → ¬0 < P u z) :
    Q * (rightRows s S a).card ≤ ∑ u ∈ S, N u z := by
  have sub : leftRows s S a ⊆ S := fun _ hu => (mem_left.mp hu).1
  have e := sum_le_sum_of_subset_of_nonneg sub (f := fun u => N u z)
    (fun u hu _ => (h.limits hu z).2.1)
  rw [sum_congr rfl (fun _ hu => h.full_before hp hs hu),sum_const,nsmul_eq_mul,
    mul_comm,h.wheel.regular ha] at e
  exact e

end Loads
end
end Triangle
