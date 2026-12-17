import Descent.Census

/-! Express the column totals without a division. The capacity lost to
the external pool of a suitable index equals the largest allowance. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

def allowance (s : W → W → Prop) (S : Finset W) (f : V → W) (d : ℕ) (i : W) : ℤ :=
  (d:ℤ) - (pool f (leftRows s S i)).card

variable {f : V → W}

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

local notation "b" => allowance s S f d

theorem priced (hf : ∀ z, Slot r g T s S q Q z (f z)) (hi : i ∈ S) :
    bill q r g T f i = Q * (b i - slack V d) ∧ 0 ≤ b i - slack V d := by
  have e := h.accounting hf hi
  have he : bill q r g T f i = Q * (b i - slack V d) := by
    unfold allowance
    simp only [mul_sub] at e ⊢
    omega
  refine ⟨he,?_⟩
  have hn : 0 ≤ bill q r g T f i := sum_nonneg fun z _ => (h.limits hi z).2.2.1
  rw [he] at hn
  exact nonneg_of_mul_nonneg_right hn h.positive

theorem three (hf : ∀ z, Slot r g T s S q Q z (f z)) (ht : t ∈ S)
    (ha : First s (leftRows s S t) a) (hj : First s (leftRows s S a) j) :
    ((part f univ t).card:ℤ) = b t + b a + b j - slack V d ∧
    b j + (pool f (rightRows s S t)).card = (d:ℤ) := by
  have has := (mem_left.mp ha.1).1
  have ea : b a = d - ((pool f (absent s S t)).card:ℤ) := by
    rw [allowance,h.wheel.first_shift ht ha]
  have ej : b j = d - ((pool f (rightRows s S t)).card:ℤ) := by
    rw [allowance,h.wheel.first_shift has hj,h.wheel.second_shift ht ha]
  have := h.divide hf t
  rw [ea,ej,allowance,slack]
  omega

theorem peak (hf : ∀ z, Slot r g T s S q Q z (f z)) :
    ∃ t ∈ S, ∃ B : ℤ, 0 < B ∧ B + (pool f (rightRows s S t)).card = (d:ℤ) ∧
      ((part f univ t).card:ℤ) ≤ 3*B ∧ b t - slack V d < (part f univ t).card := by
  obtain ⟨v,hv⟩ := h.core.balanced.nonempty
  obtain ⟨j,hj,hm⟩ := exists_max_image S b ⟨g v,h.group v hv⟩
  have hd : 0 ≤ slack V d := by unfold slack; have := h.core.size;omega
  have hp : 0 < b j := by
    have ht := (hf v).mem
    obtain ⟨a,ha⟩ := h.wheel.source ht
    have has := (mem_left.mp ha.1).1
    obtain ⟨u,hu⟩ := h.wheel.source has
    have l := (h.three hf ht ha hu).1
    have p := card_pos.mpr (show (part f univ (f v)).Nonempty from ⟨v,by simp⟩)
    have := hm (f v) ht
    have := hm a has
    have := hm u (mem_left.mp hu.1).1
    omega
  obtain ⟨a,ha,hja⟩ := h.wheel.back hj
  obtain ⟨t,ht,hat⟩ := h.wheel.back ha
  obtain ⟨eq,hc⟩ := h.three hf ht hat hja
  have := hm a ha
  have := hm t ht
  have := (h.priced hf ha).2
  exact ⟨t,ht,b j,hp,hc,by omega,by omega⟩

end Loads
end
end Triangle
