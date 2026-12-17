import Descent.Slot

/-! Vertices receiving from the terminal group can send only
within a single class or to a specified external pool. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

open scoped Classical in
theorem slot_value {q : V → ℤ} {Q : ℤ} (hr : IsOriented s) (hz : Slot r g T s S q Q z t) (hi : i ∈ S) :
    amount q (miss r) g T i z =
      Q * bit (rightRows s S t) i + amount q (miss r) g T t z * bit {t} i := by
  classical
  rcases directions hi t with he|e|e|hf
  · subst i
    simp [bit,hr.loopless]
  · rw [hz.before i (mem_left.mpr ⟨hi,e⟩)]
    simp [bit,hr.asymmetric e,different hr e]
  · rw [hz.after i (mem_right.mpr ⟨hi,e⟩)]
    simp [bit,hi,e,(different hr e).symm]
  rw [hz.far i hf]
  obtain ⟨hne,_,hne'⟩ := mem_neutral.mp (mem_absent.mp hf).2
  simp [bit,hne.symm,hne']

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem terminal (hz : Slot r g T s S q Q z t) (hm : Z t z < Q) : 0 < P t z := by
  by_contra off
  exact hm.ne (h.empty hz.mem off hz.stop)

theorem target (hz : Slot r g T s S q Q z t) (hm : Z t z < Q) (e : r z w)
    (hw : Slot r g T s S q Q w j) : s t j ∨ (j = t ∧ Z t w < Q) := by
  have le := h.through e (h.terminal hz hm)
  rcases directions hw.mem t with he|ejt|etj|hf
  · exact .inr ⟨he,le⟩
  · exact (le.ne (hw.after t (mem_right.mpr ⟨hz.mem,ejt⟩))).elim
  · exact .inl etj
  obtain ⟨a,ha,hp⟩ := hz.head
  rw [← h.wheel.first_shift hz.mem ha] at hf
  exact ((h.through e hp).ne (hw.after a (mem_right.mpr
    ⟨(mem_left.mp ha.1).1,(mem_left.mp hf).2⟩))).elim

end Loads
end
end Triangle
