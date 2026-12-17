import Descent.Types

/-! Assign each vertex its terminal index and count full and partial zeros. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

open scoped Classical in
def pool (f : V → W) (A : Finset W) := univ.filter fun z => f z ∈ A

omit [Fintype W] in
@[simp] theorem mem_pool {f : V → W} {A : Finset W} : z ∈ pool f A ↔ f z ∈ A := by
  classical
  simp [pool]

def bill (q : V → ℤ) (r : V → V → Prop) (g : V → W) (T : Finset V) (f : V → W) (i : W) :=
  ∑ z ∈ part f univ i, amount q (miss r) g T i z

variable {f : V → W}

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem accounting (hf : ∀ z, Slot r g T s S q Q z (f z)) (hi : i ∈ S) :
    bill q r g T f i + Q * (pool f (leftRows s S i)).card = Q * ((d:ℤ) - slack V d) := by
  classical
  have point (z : V) :
      Z i z = (if f z = i then Z i z else 0) + Q * bit (pool f (leftRows s S i)) z := by
    rw [slot_value h.wheel.hr (hf z) hi]
    by_cases eq : f z = i
    · simp [eq,bit,h.wheel.hr.loopless]
    have he := (hf z).mem
    simp [eq,Ne.symm eq,bit,hi,he]
  have hh := h.row_total hi
  rw [sum_congr rfl (fun x _ => point x),sum_add_distrib,← mul_sum,total,← sum_filter] at hh
  exact hh

theorem divide (hf : ∀ z, Slot r g T s S q Q z (f z)) (t : W) :
    ((part f univ t).card:ℤ) + (pool f (leftRows s S t)).card +
      (pool f (absent s S t)).card + (pool f (rightRows s S t)).card = (Fintype.card V:ℤ) := by
  classical
  have point (z : V) : bit (part f univ t) z + bit (pool f (leftRows s S t)) z +
      bit (pool f (absent s S t)) z + bit (pool f (rightRows s S t)) z = 1 := by
    have hu := (hf z).mem
    have hr := h.wheel.hr
    rcases directions (s := s) hu t with eq|e|e|m
    · simp [eq,bit,hr.loopless]
    · simp [bit,hu,e,(different hr e).symm,hr.asymmetric e,different hr e]
    · simp [bit,hu,e,(different hr e).symm,hr.asymmetric e,different hr e]
    obtain ⟨ne,k,l⟩ := mem_neutral.mp (mem_absent.mp m).2
    simp [bit,hu,ne,ne.symm,k,l]
  have e := sum_congr (s₁ := univ) rfl (fun z _ => point z)
  simpa only [sum_add_distrib,total,sum_const,nsmul_eq_mul,card_univ,mul_one] using e

end Loads
end
end Triangle
